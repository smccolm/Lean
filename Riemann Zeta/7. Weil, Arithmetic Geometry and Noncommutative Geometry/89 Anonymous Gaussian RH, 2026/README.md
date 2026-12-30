# 89 Anonymous Gaussian RH, 2026

**30 December 2026 · Kernel-checked in Lean 4.34.1.** The five public results in [RiemannHypothesisAndCodes.lean](Proof/GaussianModel/Foundations/RiemannHypothesisAndCodes.lean) cover classical RH, Hecke characters over number fields and a bound on prime ideal sums. The [audit](Proof/Audit.lean) checks the original propositions and their expanded conclusions.

## What the five theorems prove

All names below are in `GaussianFoundations.Main`. The Hecke definitions are in [HeckeRiemannHypothesis.lean](Proof/GaussianModel/Foundations/Statement/HeckeRiemannHypothesis.lean) and [CriticalLine.lean](Proof/GaussianModel/Foundations/Statement/CriticalLine.lean).

| Theorem | Checked conclusion |
| --- | --- |
| `riemann` | Mathlib’s `_root_.RiemannHypothesis`. Every zero of `riemannZeta` other than the negative even integers, with `s ≠ 1`, has real part ½. |
| `hecke` | For each unitary Hecke character over any number field there exists a meromorphic continuation of its ideal series. It is nonzero for Re(s) > ½ when the character is not the norm to the power s − 1. |
| `hecke_ideles` | For every continuous circle-valued idèle class character, the unramified Euler product has an entire numerator nonvanishing for Re(s) > ½ and at most a simple pole factor. The second conjunct proves the comparison of ideal and idèle characters, including uniqueness in the ideal-to-idèle direction. |
| `hecke_line` | Every character is induced by a primitive one. For primitive characters the entire completed function, with the indicated power-character factors when needed, satisfies the functional equation and has all its zeros on Re(s) = ½. The strip result for each character retains the norm-power exception. |
| `primeSums` | For every character that is not a norm power and every ε > 0, the sum of its values over prime ideals of norm at most x is O(x^(½ + ε)) as x tends to infinity. The statement does not assert a uniform implicit constant across characters. |

## How to check this selection

On the original Windows machine, start Docker Desktop and run [run_node89.bat](run_node89.bat). The command `cmd /c run_node89.bat --no-pause` runs unattended. It checks the Windows files and the isolated Linux manifest before invoking the build, audit and fresh replay. Local transcripts go to `logs/`.

On another Linux machine with Elan, Git, Bash and GNU coreutils, run the following in [Proof](Proof). The first run needs the pinned Lean toolchain, Mathlib and its dependencies. The `--local` option is for the existing offline cache only.

```bash
lake exe cache get
bash verify.sh --fresh
```

The default target includes all 649 modules. [verify.sh](Proof/verify.sh) compares the exact module list against the import closure, checks all declarations for nonstandard axiom dependencies and makes any Lean warning or linter finding fatal. The fresh replay checks the root and its imports in a new kernel environment.

## Source and scope

The [upstream root](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/RiemannHypothesisAndCodes.lean) is pinned to `2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474` of [constantterm/gln](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474). The 649 files are the complete import closure of that root, including the code and category material it uses. No other proof modules from that repository are included. This package has no dependency on the separate Guth–Maynard project and makes no claim about the authorship or the wider automorphic argument.

[Verification record](Verification/README.md) · [Changes](Proof/CHANGES.md) · [License](Proof/LICENSE) · [Corridor](../README.md)
