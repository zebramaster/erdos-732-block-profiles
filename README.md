# Counting profiles of pairwise balanced designs with a fixed minimum block size

**[Minhyuk Park](https://github.com/zebramaster)** · Preprint v0.2.0 · 27 December 2026

[Read the paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Main Lean theorems](Lean/General.lean) · [Verification log](verification.log) · [Versioned release](https://github.com/zebramaster/erdos-732-block-profiles/releases/tag/v0.2.0)

## Result

A pairwise balanced design on $n$ points covers every unordered pair of distinct points exactly once. Its profile is the sorted list of block sizes, including repetitions. Let $B_k(n)$ count the distinct profiles for which every block has size at least $k$.

For each **fixed** integer $k \ge 2$, as $n$ tends to infinity,

$$
\log B_k(n)=\frac{1}{2}\sqrt{n}\log n+O_k(\sqrt{n}).
$$

In particular, every $c<1/2$ gives a lower bound of $\exp(c\sqrt{n}\log n)$ for all sufficiently large $n$. The threshold can depend on both $c$ and $k$. The leading coefficient is sharp. This result makes no assertion about the endpoint inequality with $c=1/2$.

The paper sharpens the counting result associated with [Erdős problem 732](https://www.erdosproblems.com/732). [Colbourn, Phelps and Rödl](https://doi.org/10.4153/CMB-1984-057-0) established the order of growth of the logarithm and asked on p. 378 whether the lower coefficient must tend to zero with $k$. [Alon's Theorem 4.5](https://web.math.princeton.edu/~nalon/PDFS/sum280.pdf) gives the lower coefficient $1/2$ for $k=2$. The recognition question in problem 732 is separate.

## Formal proof

| Declaration | Statement |
| --- | --- |
| [`E732.fixed_k_bounds`](Lean/General.lean#L31) | Two-sided estimates with an error of order $\sqrt n$ for fixed $k$ |
| [`E732.fixed_k_limit`](Lean/General.lean#L57) | The normalized logarithm tends to $1/2$ |
| [`E732.cpr`](Lean/Corollary.lean#L8) | A lower coefficient can be chosen before the minimum block size |

The [recorded verification](verification.log) built 35 modules and checked 23 axiom reports. The transitive audit covered 1,643 local theorems and found only `propext`, `Classical.choice` and `Quot.sound`. The kernel replay checked 1,918 declarations over the imported libraries. [FinalAudit.lean](Lean/FinalAudit.lean) lists the statements and definitions for inspection.

### Reproduce the verification

Use Lean 4.33.1, Python 3.10 or newer and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. From this directory with elan and Lake installed, prepare the pinned Mathlib dependency and its compiled cache.

    lake update
    lake exe cache get

In a POSIX shell, run the following command. Substitute python3 for python as needed.

    lake env python -B verify.py --lean "$(lean --print-prefix)/bin/lean" --jobs 2

In PowerShell, run these commands after dependency setup.

    $env:PYTHONUTF8 = '1'
    $compiler = Join-Path (lean --print-prefix) 'bin/lean.exe'
    python -B verify.py --lean $compiler --packages .lake/packages --jobs 2

For the recorded Windows run we passed the path of the installed compiler and the path of an existing Lake packages directory with the matching Mathlib checkout. The script checks the Lean version. Check the Mathlib revision separately with git -C .lake/packages/mathlib rev-parse HEAD. Use --jobs 1 if memory is limited. The argument --plan prints a source inventory without checking any proofs.

The verifier hashes the local source closure, compiles it in a fresh temporary directory with Lean trust level 0, checks axiom reports, then runs Replay.lean. This reloads local declarations in one kernel environment over the installed Mathlib and Batteries.Tactic.Lemma imports. It traverses the dependencies of all local theorem declarations and allows only propext, Classical.choice and Quot.sound. Existing local object files are not needed. The dependency libraries and Lean itself are trusted. Warnings emitted by the adapted PNT+ sources are recorded in the log.

## Citation and provenance

Minhyuk Park. *Counting profiles of pairwise balanced designs with a fixed minimum block size*. Preprint, version 0.2.0, 27 December 2026. [Release and source archive](https://github.com/zebramaster/erdos-732-block-profiles/releases/tag/v0.2.0).

Please cite the version you use. [CITATION.cff](CITATION.cff) provides citation metadata. [SHA256SUMS](SHA256SUMS) lists the SHA-256 digests of the other files in this release. Run `sha256sum -c SHA256SUMS` from the repository root on systems with GNU coreutils.

Minhyuk Park directed this project. OpenAI Codex (GPT-6) developed the proof, including the grid construction, wrote the new Lean code, drafted the manuscript and assisted with the literature search. The preprint has not been peer reviewed. The literature review is incomplete and no claim of priority is made.

See [NOTICE](NOTICE) for attribution and licensing of third-party sources. No additional reuse license is granted for the original material in this release.
