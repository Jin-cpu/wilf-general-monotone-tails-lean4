#!/usr/bin/env python3
"""Verify every archived file against SHA256SUMS.txt without running research code."""
import hashlib
from pathlib import Path,PurePosixPath
import sys

root=Path(__file__).resolve().parent
manifest=root/'SHA256SUMS.txt'


def main():
    seen=set()
    for line in manifest.read_text(encoding='utf8').splitlines():
        expected,name=line.split('  ',1)
        p=PurePosixPath(name)
        if (len(expected)!=64 or p.is_absolute() or '..' in p.parts or
            '\\' in name or ':' in name or name in seen):
            raise SystemExit('Invalid entry: '+name)
        target=root/p
        if not target.is_file() or root not in target.resolve().parents:
            raise SystemExit('Missing or external file: '+name)
        if hashlib.sha256(target.read_bytes()).hexdigest()!=expected:
            raise SystemExit('Hash mismatch: '+name)
        seen.add(name)
    if not seen:raise SystemExit('Empty manifest')
    print(f'PASS {len(seen)} file hashes. Extra local files are ignored.')


if __name__=='__main__':main()
