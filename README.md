# Swarm Math

## Diagonal Ramsey bound (base 2.9921, Lean 4)

For all sufficiently large $k$, the diagonal Ramsey number satisfies $R(k,k)<2.9921^k$.
The Lean proof covers the full argument from finite graphs to the numerical inequalities.

[Proof and verification instructions](./diagonal-ramsey-2.9921/) · [Final theorem](./diagonal-ramsey-2.9921/RamseyLean/Subthree/RamseyBound.lean) · [Lean output](./diagonal-ramsey-2.9921/RamseyLean/Checks/result.txt) · [Paper (PDF)](./diagonal-ramsey-2.9921/ramsey-proof.pdf)

The paper predates the completed formalization. Its first-page status note describes the earlier draft.

## Earlier diagonal Ramsey bound (base 2.9947, research draft)

[A proposed diagonal Ramsey bound below three (PDF)](./diagonal-ramsey-2.9947/ramsey-proof.pdf) · [LaTeX, verification code, tables, and logs (ZIP)](./diagonal-ramsey-2.9947/ramsey-verification.zip)

The draft proposes $R(k,k)<2.9947^k$ for all sufficiently large $k$. The verification programs check the numerical inequalities in Part VII. The mathematical argument, including the reduction from graphs to probability laws, still needs independent review.

## Uniform Ramsey bound (base 3.135, Lean 4)

[A uniform Ramsey bound from two overlaps (PDF)](./uniform-ramsey-3.135/ramsey-3.135-two-overlaps.pdf) · [LaTeX, Lean proof, and numerical certificate (ZIP)](./uniform-ramsey-3.135/ramsey-3.135-two-overlaps-latex-and-lean.zip)

For sufficiently large $k+\ell$, the paper proves

$$
R(k,\ell)<\exp(1.14254\sqrt{k\ell})<3.135^{\sqrt{k\ell}}.
$$

In particular, $R(k,k)<3.135^k$ for all sufficiently large $k$.

The proof adapts the book method of CGMS by simultaneously growing a red and a blue clique, governed by a single weight function. Taking the minimum of the 2 extension gains eliminates dependence on edge color, while viewing centered neighborhood overlaps as Gram matrices makes every mixed moment nonnegative. A single analytic inequality ties these observations together. The entire proof is formally verified in Lean 4.

---

We’ll add more results obtained with a 6.3 Astra swarm.
