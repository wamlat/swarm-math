# What follows from the rate, and what limits these local tests

[RamseyFurther.lean](RamseyFurther.lean) imports the unconditional result. Neither the supplement nor its assumptions are inputs to [the main proof](../Subthree/RamseyBound.lean).

## A sharper decimal bound

`Subthree.eventual_of_rate` proves the eventual bound for every base strictly above \(\exp(1.095958892)\). A rational lower estimate for the logarithm with 20 terms gives \(\exp(1.095958892)<2.992050361433\). So `Subthree.ramsey_2992050361433` proves
\[
  R(k,k)<2.992050361433^k
\]
for all sufficiently large \(k\). This uses the same rate as the main proof. There is no numerical search or change of parameters.

## Can this price argument reach a base below 2?

The following restriction applies only to the local criterion defined by `Subthree.PriceLimit.Cover`. It leaves open the possibility of stronger arguments using graph structure.

At a density \(0<d<1\), take both regular scores and both jump scores to be zero, use no Poisson points and draw a single colour for every test. With the first column mass normalized to 1, write \(u\) for the second mass, \(w>0\) for the row weight and \(a,c\) for the two prices. The two caps are
\[
 D_R=\exp(-(a+\log d)/w),\qquad
 D_B=\exp(-(c+u\log(1-d))/w).
\]
If \(D_R+D_B\ge 1\), assign the two colours probabilities proportional to the caps. The zeroth order tests hold since each probability is at most its cap and the fees are nonnegative. The positive orders have no tuples to count. The lemma `law_of_sum` checks the full predicate `Ramsey.Model.AllPrices` with this common law. It makes no claim that a graph maximizer realizes the law.

To exclude the law requires \(D_R+D_B<1\). In particular their product is below \(1/4\), which forces a combined row charge of at least \(2w\log 2\). The lemma `prices` rounds this down to \(1.386w\).

For an arbitrary height profile on the 400-step grid, `Cover` assumes the starting height at index 4 is at least 0.014. It requires a successful offer in either colour order for every density allowed by the slope condition. Each offer has positive budget slack at the right endpoint, nonnegative intercepts, supports the height at index 60 in both columns, and excludes the zero-score law at the specified densities. These assumptions are explicit in the Lean file. Their implication is a restriction on such certificates, independent of the particular profile chosen.

The proof propagates affine lower bounds using three densities. At 0.78 and 0.604 it obtains \(F(0.15)\ge 0.207\) and \(F(0.35)\ge 0.322\), respectively. At density 0.5 the supports at 0.15 give \(2 F(0.5)\ge 0.814\). The theorem `Cover.base_floor` concludes
\[
  2.256 < \exp(2 F(0.5)).
\]
This is a lower bound on the base of the specified proof scheme. It gives no lower bound on the actual Ramsey numbers.

## Reproduction

From the project root after the main build, run

```sh
lake env sh -c 'cd Checks && lean -j2 -o RamseyFurther.olean RamseyFurther.lean'
lake env sh -c 'export LEAN_PATH="$PWD/Checks:$LEAN_PATH" && leanchecker -v RamseyFurther'
```

[The check output](further.txt) includes the main statements of the supplement, their axiom lists, and the separate kernel replay.
