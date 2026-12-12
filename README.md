# Swarm Math

[A uniform Ramsey bound from two overlaps (PDF)](./uniform-ramsey-bound-from-two-overlaps.pdf) · [LaTeX, Lean proof, and numerical certificate (ZIP)](./uniform-ramsey-bound-from-two-overlaps-latex-and-lean.zip)

In the above, we prove that, for sufficiently large $k+\ell$,

$$
R(k,\ell)<\exp(1.14254\sqrt{k\ell})<3.135^{\sqrt{k\ell}}.
$$

The proof adapts the book method of CGMS by simultaneously growing a red and a blue clique, governed by a single weight function. Taking the minimum of the 2 extension gains eliminates dependence on edge color, while viewing centered neighborhood overlaps as Gram matrices makes every mixed moment nonnegative. A single analytic inequality ties these observations together. The entire proof is formally verified in Lean 4.

We’ll add more results obtained with a 6.3 Astra swarm.
