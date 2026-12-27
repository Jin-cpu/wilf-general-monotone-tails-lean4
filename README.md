# Monotone low tails in 010-avoiding inversion sequences

Jing Wang · North China Electric Power University · 220261020419@ncepu.edu.cn  
Research manuscript and reproducibility snapshot · [v1.1.0](https://github.com/Jin-cpu/wilf-general-monotone-tails-lean4/releases/tag/v1.1.0) · 27 December 2026

[Manuscript](paper/manuscript.pdf) · [Editable source](paper/manuscript.tex) · [中文导读](README.zh-CN.md) · [Formal verification boundary](verification/FORMAL.md)

## What this package contains

The paper studies a nonempty family of clean high subsequences with a common low tail of distinct letters. On standard inversion sequences avoiding 010 the ordinary equivalence holds exactly for tail lengths one and two. Equality of the full occurrence distributions holds exactly at length one. Theorems 1–3 specify the first differences. Theorem 7 evaluates the entire first signed polynomial by three prefix tables. Corollary 8 explains the square-moment exceptions.

Theorems 12–13 give the avoidance and first-moment tests for positive nondecreasing bounds. Corollary 16 gives the finite overlap table for ordinary equivalence on a fixed alphabet. Theorem 17 tests the first two possible distributional differences for arbitrary such bounds. Theorem 18 gives a complete strong test on a fixed alphabet for one prefix. Theorem 19 deals with pairs in the structured list of Corollary 4. The paper does not give a full strong criterion for arbitrary nondecreasing bounds and prefix families.

The accompanying Lean proofs cover the two-letter positive theorem and specified algebraic steps. The paper gives the other proofs. Numerical comparisons test finite instances.

For citation details, see [CITATION.cff](CITATION.cff). The [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25673371) (`10.5281/zenodo.25673371`) covers all releases of this [repository](https://github.com/Jin-cpu/wilf-general-monotone-tails-lean4). The [earlier length-four classification](https://doi.org/10.5281/zenodo.25649643) has its own archive. See [LICENSE](LICENSE) for the MIT license.

## Reproduce from a clean extraction

Run the commands from the folder containing this file. Verify the snapshot before editing. Git checks out text files with LF line endings for byte-exact verification. The numerical checks build in the system temporary directory. Lean needs a writable project directory for build products and logs. Python 3.10+ uses only its standard library. The enumerators need rustc with Rust 2021 edition support. The proof project needs Lean 4.36.0, Lake and leanchecker on PATH, normally supplied by the pinned Lean toolchain. Install dependencies before running offline.

~~~text
python -B verify.py
python -B reproduce.py --quick
python -B reproduce.py
python -B lean/check.py --replay
~~~

The first command checks every file listed in [SHA256SUMS.txt](SHA256SUMS.txt). The quick check uses the flags, platforms, late and blocks suites. The full run compiles both Rust files with overflow checks into a temporary directory, runs the Python suites with assertions enabled, and compares every requested output to the corresponding shipped file, normalizing CRLF to LF. Use a new folder name with --out to keep the tables and a timing log. The separate --generate option skips the comparison and requires --out. It is intended for regenerating reference outputs.

~~~text
python -B reproduce.py --only standard pairs --out rerun
python -B reproduce.py --only fixed profile blocks
python -B lean/check.py --plan
~~~

Each Windows build, replay and numerical suite uses a separate Job Object with 4096 MiB and 360 seconds for its process tree. These are per-task limits. A full run takes longer than one task. The portable numerical driver sets a 360-second subprocess timeout on other systems. The Windows memory cap does not apply there. The shell transcript and [recorded timings](verification/recompute.tsv) give the environment and observed usage. Lean logs from a rerun are written separately from the archived ones.

The LaTeX source is a single file. Run Tectonic on paper/manuscript.tex, or use a conventional LaTeX installation with Latin Modern, AMS packages, booktabs, geometry and hyperref. No other project file is needed by the source. A first Tectonic run may require its standard package bundle. The supplied PDF was built with Tectonic 0.17.0 and `SOURCE_DATE_EPOCH=1798329600` (27 December 2026, 00:00 UTC) to fix the PDF timestamp. Rendering the paper is independent of the computational tests.

## Interpret the data

All gaps are signed. With I for the increasing tail and D for the decreasing tail, E is $F_D-F_I$. A sparse list such as 2:-3,3:3,7:1,8:-1 denotes coefficients indexed by exponent. A dash denotes an inapplicable field, an undetected difference within the tested horizon, or an empty sparse polynomial in a polynomial column. Import pattern and flag columns as text so that leading zeros survive.

- hitI and hitD count words with a positive occurrence count. Thus gap0 is hitD minus hitI, also the avoidance count for I minus that for D. The constant coefficient of E is its negative.
- firstI, firstD, secondI and secondD are raw sums of the first and second powers over all host words. gap1 and gap2 have order D minus I. In standard.tsv the individual totals are at N. The columns ending in at_strong refer to the first distributional difference.
- For general bounds, U counts stem and set choices and V counts pointed choices. The residual column records the multiplicity of each unfulfilled size. For the flag suites a dash under predicted_strong means that only avoidance and first moments were predicted in that suite. See early.tsv for the stronger short-window comparison.
- In bounds.tsv a blank candidate time means that it is not needed within the supplied horizon. T is searched only up to the earlier applicable cutoff. Tgap is the contribution under capped bounds. When growth and a transition coincide, the total gap is larger.
- The fixed-list pair table uses the explicit order $F_a-F_b$ and records only positive-degree terms. The constant term can be recovered by subtracting their sum from zero. In fixed.tsv columns C1, C2, C3 give coefficients by the number of levels above $b_0=w+k$, evaluated at the offsets specified in the header. If the two offsets differ, the C1 column applies at the smaller alphabet and is zero at the earlier offset.
- The input notation for the example programs is a comma-separated set of reduced digit strings. Each digit is one rank. This is a convenience for the tests and imposes a ten-rank input convention. Direct Rust traversal limits both length and alphabet size to 30. The support enumerator limits their sizes to 16. These implementation limits are independent of the mathematical statements.

## Tests and separate methods

| File | Rows | Check |
|---|---:|---|
| [standard.tsv](data/standard.tsv) | 81 | First hit, U and V, first distributional length and every signed coefficient there, first ordinary and linear gaps at N. |
| [flags.tsv](data/flags.tsv) | 26 | Leading formulas with nonconstant bounds. |
| [platforms.tsv](data/platforms.tsv) | 43 | Short plateaux, jumps and residual states. |
| [bounds.tsv](data/bounds.tsv) | 76 | Competing transition and growth lengths, including ties and truncated horizons. |
| [late.tsv](data/late.tsv) | 62 | Delayed growth of the bound. The same suite asserts 510 adjacent-level comparisons. |
| [early.tsv](data/early.tsv) | 373 | First two possible distributional lengths for general bounds. Checks all coefficients at the first nonzero test or equality through both. |
| [pairs.tsv](data/pairs.tsv) | 48 | First distributional length in fixed lists, the offset-two polynomial where applicable and predicted square gaps. |
| [fixed.tsv](data/fixed.tsv) | 125 | 534 coefficient checks grouped by exact alphabet size, independent of the value of a constant bound. |
| [profile.tsv](data/profile.tsv) | 31 | 21 overlap rows with cut and gap multiplicities, 20,160 packing comparisons in one summary row, and 9 direct word checks. |
| [blocks.tsv](data/blocks.tsv) | 36 | Residual kernels, transition kernels, plane-forest bijectivity and the interval comparison. |
| [fibres.txt](data/fibres.txt) | 4 | Contracted marked-block fillings for $2\le k\le5$. |
| [constant.tsv](data/constant.tsv) | 9 | Two-block expansion from near-increasing permutations and square-moment test for $2\le k\le10$. |

Suite sizes overlap. They are counts of tests or table rows and are not a count of independent theorems.

[direct.rs](src/direct.rs) extends clean words and carries each choice of positions for every live occurrence. It prunes prefixes that cannot contribute a positive count. [support.rs](src/support.rs) instead starts with one distinguished occurrence and inserts extra letters on a specified ordered alphabet. Equal host words are collected with their multiplicities. It checks the coefficients in the basis $\binom b d$ without using the block formulas. The Python code computes the structural predictions. Its local checks also enumerate small disjoint-support fillings, independent of closed kernel sums.

## Examples

~~~text
python -B src/expansion.py 021 3
python -B src/expansion.py 00000 2
python -B src/expansion.py 021,101 3
python -B src/pairs.py 00 5 2 3
python -B src/early.py 000 2 3,3,3,5,5,5,5,5,5,5
python -B src/alphabet.py 021 2 6
python -B src/alphabet.py 021 2 7
python -B src/profile.py 021 3 10
~~~

The second example returns $-3q^2+3q^3+q^7-q^8$ at 14. The fourth has a square gap of 10 at length 16. The two constant-alphabet tests with high prefix 021 separate at lengths 8 and 7 respectively. The symbol n=None in the early test only says that no available test through $L+k+2$ separated.

## Audit records

[Initial generation](verification/generate.txt) · [Data hashes and timing](data/run.tsv) · [Clean-copy comparison](verification/recompute.txt) · [Lean build and replay](verification/lean_full.txt) · [Axiom list](verification/lean/axioms.tsv)

The initial generation and the separate full comparison were run with Python 3.14.7 and rustc 1.100.0 on Windows. All twelve outputs matched. The MIT notice retained in the Lean project accompanies the reused proof sources.
