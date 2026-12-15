# Diagonal Ramsey numbers below three

Let $R(k,k)$ be the least number of vertices that forces a clique or an independent set of size $k$ in every simple graph. For all sufficiently large integers $k$,

$$
R(k,k)<2.9921^k.
$$

The threshold for $k$ is existential. The proof also gives

$$
\limsup_{k\to\infty}R(k,k)^{1/k}\leq \exp(1.095958892).
$$

## Where to start

| File | Contents |
| --- | --- |
| [Final theorems](RamseyLean/Subthree/RamseyBound.lean) | `Subthree.ramsey_29921`, its natural-number version, and the bound on the limit superior |
| [Ramsey number](RamseyLean/Overlaps/Ramsey.lean) | The least forcing number, defined using Mathlib's clique and independent-set predicates |
| [Direct checks](RamseyLean/Checks/Check.lean) and [Lean output](RamseyLean/Checks/result.txt) | The graph statement and exact comparison $R(k,k)\,10000^k<29921^k$, with axiom dependencies |
| [Proof guide](RamseyLean/README.md) | The graph argument, probability reduction, analytic estimates, and numerical certificates |
| [Paper](ramsey-proof.pdf) and [LaTeX source](RamseyLean/Paper/ramsey-proof.tex) | The research draft. Its verification status was written before the Lean proof was completed. |

## Verification

The project pins Lean and Mathlib 4.35.0. The recorded kernel replay covered 4,761 local modules in stages. After the initial 1,577-module replay, each stage checked the source and compiled hashes of inherited modules and replayed the additions and updated public import.

The [axiom audit](RamseyLean/axioms.txt) covered 130,880 named public theorems and lemmas. The final result has no hypotheses, and its only axiom dependencies are `propext`, `Classical.choice`, and `Quot.sound`. The [verification log](RamseyLean/verification.txt) records compilation, kernel replay and the numerical checks.

To rebuild and replay the proof from the repository root, use Elan, Python 3.10 or later and a POSIX shell. The first run downloads dependencies, needs several GB of free disk space and can take hours.

```sh
cd diagonal-ramsey-2.9921/RamseyLean
shasum -a 256 -c SHA256SUMS
sh verify.sh
lake env lean Checks/Check.lean
```

On Linux, `sha256sum -c SHA256SUMS` also checks the manifest.

## Supplement

The [separate Lean supplement](RamseyLean/Checks/Further.md) derives the eventual bound with base $2.992050361433$ from the same rate. It also gives a limitation of a specified class of local price arguments. That limitation concerns the proof method and gives no lower bound on Ramsey numbers.
