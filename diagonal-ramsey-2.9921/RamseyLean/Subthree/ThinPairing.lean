import Subthree.IntactPair

/-! A small test cannot retain a product in which every left index contributes an inverse power. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Retain
variable {W : ℕ → Type} [∀ i, Fintype (W i)] 
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

  {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]

variable (g : B ⊕ C ≃ A) (k : B ⊕ D ≃ E) (z : Seq (Slots A I))
  (X : Test (Arr C I) (Arr D I))

lemma thin_zero {r : ℕ} (ht : Thin n r X)
    (_hm : 0 ≤ M) (ho : ∀ᶠ i in U, Op (mat g z i) (M/(n i:ℝ)^r)) :
    image (applyRight g k z X) = 0 := by
  apply norm_eq_zero.mp
  apply tendsto_nhds_unique (image_norm _)
  have hu := ht.const_mul M
  rw [mul_zero] at hu
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
  filter_upwards [ho] with i hi
  rw [← mat_norm k,applied]
  exact (hi _).trans_eq (by ring)

variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (W i)]

theorem test_perp [Nonempty C] (h : Regime μ x n d b a c) (hz : Primitive (image z))
    (ht : Thin n (Fintype.card B) X) :
    image (applyRight g k z X) ∈ (pairs h.moments E)ᗮ := by
  apply pairs_perp
  rintro _ ⟨H,_,_,e,f,rfl⟩
  rw [real_inner_comm]
  by_cases he : ∃ j, ∀ t, inside k e j t
  · obtain ⟨j,hj⟩ := he
    exact intact g k z X hz h.moments e f j hj
  obtain ⟨M,hM,ho⟩ := h.crossing_rate k e f (not_exists.mp he)
  rw [test_adjoint,thin_zero k g _ X.flip ht.flip hM ho,inner_zero_right]

end Retain

end Residual

end Subthree.Frob
