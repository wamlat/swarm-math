import Subthree.PivotColumnLimit

/-! A product of two linear terms vanishes in the tests when both dual fourth moments are small. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Pivot
open Retain
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {x z : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
  {X Y : ∀ i, Matrix (I i) (J i) ℝ} {Z : ∀ i, Matrix (J i) (K i) ℝ}
  {B C M ε δ a b : ℝ}

lemma Fourth.add (hx : Fourth μ n x) (hz : Fourth μ n z) :
    Fourth μ n (fun i w => x i w + z i w) := by
  unfold Fourth at *
  have ht := (hx.add hz).const_mul 768
  rw [add_zero,mul_zero] at ht
  apply squeeze_zero _ _ ht
  · exact fun i => mul_nonneg (sq_nonneg _) (Slots.gram_nonneg _ _ _)
  intro i
  apply (mul_le_mul_of_nonneg_left (fourth_add (μ i) (x i) (z i)) (sq_nonneg _)).trans
  exact le_of_eq (by ring)

lemma Fourth.unit (hx : Fourth μ n x) (e : ∀ i, I i × J i ≃ L i)
    (v : ∀ i, Vec (J i)) (hv : ∀ i, ‖v i‖ = 1) :
    Fourth μ n (fun i => paired (e i) (x i) (fun _ => v i)) := by
  unfold Fourth
  simp_rw [paired_unit _ _ _ (hv _)]
  exact hx

lemma Fourth.unit_left (hy : Fourth μ n y) (e : ∀ i, I i × J i ≃ L i)
    (v : ∀ i, Vec (I i)) (hv : ∀ i, ‖v i‖ = 1) :
    Fourth μ n (fun i => paired (e i) (fun _ => v i) (y i)) := by
  unfold Fourth
  simp_rw [paired_swap (e _) (fun _ => v _) _,paired_unit _ _ _ (hv _)]
  exact hy

lemma Fourth.pair (hx : Fourth μ n x) (hy : Fourth μ n y) (e : ∀ i, I i × J i ≃ L i) :
    Columns μ n (fun i => paired (e i) (x i) (y i)) := by
  unfold Fourth at hx hy
  have ht := (hx.add hy).sqrt
  rw [add_zero,Real.sqrt_zero] at ht
  apply Invisible.gram
  apply squeeze_zero (fun _ => by positivity) _ ht
  intro i
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,← mul_add]
  exact mul_le_mul_of_nonneg_left (paired_fourth _ _ _ _) (sq_nonneg _)


end Pivot

end Residual

end Subthree.Frob
