import Subthree.FactorialGrowth

/-! The limiting second moment is homogeneous and insensitive to
null representatives. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

open Overlaps
variable {W : ℕ → Type} [∀ i, Fintype (W i)]
  (μ : ∀ i, Weights (W i)) (T : ∀ i, W i → Vec (I i))

variable {μ T}

lemma HasMoments.second_bound (h : HasMoments μ T) (z : Seq (Cols I)) :
    second μ T z ^ 2 ≤ (‖image z‖^2)^2 *
      limit (fun i => gramMoment (μ i) (T i) 2) :=
  le_of_tendsto_of_tendsto' ((h.second_limit z).pow 2)
    ((((image_norm z).pow 2).pow 2).mul (h 1).converges)
    (fun i => evaluation_bound (μ i) (T i) (z.val i) 2)

lemma HasMoments.second_zero (h : HasMoments μ T) {z : Seq (Cols I)} (hz : image z = 0) :
    second μ T z = 0 := by
  have hu := h.second_bound z
  rw [hz,norm_zero] at hu
  nlinarith

lemma HasMoments.second_smul (h : HasMoments μ T) (c : ℝ) (z : Seq (Cols I)) :
    second μ T (c • z) = c^2 * second μ T z := by
  apply tendsto_nhds_unique (h.second_limit _)
  apply ((h.second_limit z).const_mul (c^2)).congr'
  filter_upwards with i
  simp only [Ultra.Seq.smul_val, Tensor.evaluation,real_inner_smul_left,mul_pow,Weights.mean_scale]

lemma Primitive.smul {x : Space (Slots A I)} (h : Primitive x) (c : ℝ) :
    Primitive (c • x) := by
  intro B C _ _ _ _ _ _ e y z
  rw [real_inner_smul_left,h B C e y z,mul_zero]

end Tensor
end Subthree.Frob
