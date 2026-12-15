import Subthree.GeneratorDistance

/-! Arbitrary fixed accuracy suffices for membership in the closed quadratic span. Every approximant uses a fixed number of genuine generators. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Quad
open Overlaps Tensor

variable {V W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {x y : ∀ i, W i → Vec (I i)}

open Subthree.Frob.Quad.Partition Ent.Normal
variable {ν : ∀ i, Weights (V i)} {R : ∀ i, W i → V i → ℝ}
  {r : ℕ → ℝ} {u δ c p a H D B C ε : ℝ} {k l : ℕ}
  {z : ∀ i, V i → Vec (I i)}
  {X : Seq (Mats V (IJ I))} {M : Multiplier W V}

variable [∀ i, DecidableEq (I i)]

theorem of_approximation (hn : Tendsto n U atTop)
    (hm : ∀ᶠ i in U, M.T i = encode (μ i) (ν i) (R i))
    (hx : ∀ᶠ i in U, X.val i = features (ν i) (z i) (z i))
    (hs : ∀ ε : ℝ, 0 < ε → ∃ (l : ℕ) (C : ℝ), ∀ᶠ i in U,
      Approximates (μ i) (answer (ν i) (Weighted.flip (R i)) (z i)) (n i) k l C ε) :
    (M.left (IJ I)).lift (image X) ∈ Support.span (family μ I n) := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨l,C,h⟩ := hs (ε^2/2) (half_pos (pow_pos he 2))
  unfold Approximates at h
  obtain ⟨w,hw⟩ := witnesses h
  let y (j : Fin l) (i : ℕ) := scaleUp (n i) (w i j)
  have hy (j : Fin l) : Family μ n (y j) :=
    ⟨k,C,hw.mono fun i hi => hi.1 j⟩
  choose Y hY hY' using fun j : Fin l => (hy j).realize
  refine ⟨-(∑ j, (Y j).elem),?_,?_⟩
  · exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨Y j,hY j,rfl⟩)
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  apply lt_of_le_of_lt _ (half_lt_self (pow_pos he 2))
  apply distance_sum
  filter_upwards [hm,hx,hw,hn.eventually (eventually_gt_atTop 0)] with i hm' hx' hw' hi
  rw [hm',hx']
  change dist _ (-(∑ j, (√(n i:ℝ))⁻¹ • (Y j).T i)) ^ 2 ≤ _
  simp only [hY',matrix,y,scaled_features _ _ hi]
  rw [encode_features,display_sum]
  exact hw'.2

end Quad
end Subthree.Frob
