#!/usr/bin/env python3
"""Build the Lean sources in dependency order. Optional kernel replay per module.

Python 3.10+, standard library only. Install the toolchain in lean-toolchain.
Windows uses safe_lean.py. Other platforms use Lake in a single-thread environment.
No build products are deleted. To test from scratch extract the sources again.
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import time
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
BANNED = re.compile(r'\b(?:sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by|extern|run_tac|evalExpr)\b')


def sources():
    src = {'Wilf':ROOT/'Wilf.lean'}
    src.update({'Wilf.'+path.stem:path for path in sorted((ROOT/'Wilf').glob('*.lean'))})
    return src


def build_plan(target):
    src = sources()
    deps, content = {}, {}
    for name, path in src.items():
        text = path.read_text(encoding="utf8")
        if m := BANNED.search(text):
            raise ValueError(f"{name} contains excluded token {m.group()}")
        content[name] = text
        deps[name] = []
        for line in text.splitlines():
            line = line.strip()
            if line.startswith("import "):
                module = line[7:].strip()
                if module == "Init":
                    continue
                if module not in src:
                    raise ValueError(f"Unknown import {module} in {name}")
                deps[name].append(module)
    if target not in src:
        raise ValueError(f"Unknown target {target}")
    plan = []
    active = set()

    def visit(name):
        if name in plan:
            return
        if name in active:
            raise ValueError("Dependency cycle at "+name)
        active.add(name)
        for x in deps[name]:
            visit(x)
        active.remove(name)
        plan.append(name)
    visit(target)
    if target == "Wilf" and set(plan) != set(src):
        raise ValueError("Unreachable modules "+str(sorted(set(src)-set(plan))))
    return plan,content


def digest(plan, content):
    acc=sha256()
    for name in sorted(plan):
        acc.update((name+"\n"+content[name]+"\n").encode())
    for path in ("lakefile.toml","lean-toolchain","lake-manifest.json"):
        acc.update((ROOT/path).read_text(encoding="utf8").encode())
    return acc.hexdigest()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--target", default="Wilf", help="e.g. Wilf.Flag for the flagged bijection")
    ap.add_argument("--plan",action="store_true",help="show order and exit")
    ap.add_argument("--replay",action="store_true",help="also replay each compiled module against its imports")
    ap.add_argument("--log-dir",type=Path,default=ROOT/"check-logs")
    ap.add_argument("--timeout",type=int,default=360,help="per module on Windows, in seconds")
    opts=ap.parse_args()
    plan,content=build_plan(opts.target)
    sig=digest(plan,content)
    print("Lean source SHA-256",sig,flush=True)
    if opts.plan:
        print(len(plan),"targets")
        print(" ".join(plan))
        return
    log=opts.log_dir.resolve()
    log.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ,PYTHONUTF8="1",LEAN_NUM_THREADS="1")
    guard=([sys.executable,"-B","safe_lean.py","--max-mb","4096",
            "--timeout",str(opts.timeout),"--"] if os.name=="nt" else [])
    summary=log/"run.tsv"
    summary.write_text("operation\tmodule\tseconds\tMiB\texit\n",encoding="utf8")
    audited={}
    t0=time.monotonic()
    def run(action, module, args):
        t=time.monotonic()
        p=subprocess.run(guard+args,cwd=ROOT,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        elapsed=time.monotonic()-t
        msg=p.stdout.decode("utf8",errors="replace")
        path=log/(module+"."+action+".log")
        path.write_text(msg,encoding="utf8")
        peak=re.search(r'PeakJobMemoryUsed=([0-9.]+)MB',msg)
        mb=peak[1] if peak else "-"
        bad=[]
        if p.returncode or (guard and "status=OK exit=0" not in msg):
            bad.append("nonzero exit or missing guard status")
        if action=="build":
            if "Build completed successfully" not in msg:
                bad.append("missing build success")
            if re.search(r'(?mi)^(?:warning|error):|\bsorryAx\b',msg):
                bad.append("warning or error")
            for n,ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",msg):
                found={v.strip() for v in ax.split(",") if v.strip()}
                if found-ALLOWED:
                    bad.append(n+" uses "+str(found-ALLOWED))
                audited[n]=sorted(found)
            for n in re.findall(r"'([^']+)' does not depend on any axioms",msg):
                audited[n]=[]
        elif "replaying "+module not in msg:
            bad.append("missing replay confirmation")
        with summary.open("a",encoding="utf8") as f:
            f.write(f"{action}\t{module}\t{elapsed:.2f}\t{mb}\t{p.returncode}\n")
        print(f"{action:6} {module:<26} {elapsed:7.2f}s  {mb:>8} MiB",flush=True)
        if bad:
            print(msg[-2500:])
            raise SystemExit(f"{module} failed {', '.join(bad)}. See {path}")
    for i,module in enumerate(plan,1):
        print(f"[{i}/{len(plan)}]",end=" ",flush=True)
        run("build", module, ["lake","build",module])
        # A namespace target 'Wilf' would expand into a parallel check of
        # every descendant. The root has imports and audit commands only.
        if opts.replay and module!="Wilf":
            run("replay",module,["lake","env","leanchecker","-v",module])
    required=set(re.findall(r"^#print axioms (\S+)",content["Wilf"],re.M)) if opts.target=="Wilf" else set()
    missing=required-set(audited)
    if missing:
        raise SystemExit(f"Missing axiom reports {sorted(missing)}")
    if digest(*build_plan(opts.target))!=sig:
        raise SystemExit("Sources changed during this run")
    report=[f"{n}\t{', '.join(audited[n])}" for n in sorted(audited)]
    (log/"axioms.tsv").write_text("declaration\taxioms\n"+"\n".join(report)+"\n",encoding="utf8")
    message=f"PASS {len(plan)} targets, {len(audited)} axiom reports, replay={opts.replay}, {time.monotonic()-t0:.2f}s"
    (log/"status.txt").write_text(sig+"\n"+message+"\n",encoding="utf8")
    print(message)

if __name__=="__main__":
    main()
