import Subthree.Unweight

/-! A rectangular matrix with small Frobenius and operator norms
defines a probe for the weighted projection theorem. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Signs
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {R : W → V → ℝ} {X : Matrix W I ℝ}
  {s a b c d u η : ℝ}

lemma functions_energy (μ : Weights W) (X : Matrix W I ℝ) :
    μ.mean (fun i => lengthSq (functions μ X i)) ≤ ‖X‖^2 := by
  rw [norm_square,sum_comm]
  simp only [lengthSq,Labels.mean_fin]
  exact sum_le_sum fun l _ => unweight_sq μ (fun i => X i l)

lemma functions_action (μ : Weights W) (X : Matrix W I ℝ) (v : I → ℝ) :
    μ.mean (fun i => dot v (functions μ X i) ^ 2) ≤ ∑ i, (∑ l, X i l*v l)^2 := by
  have he (i : W) : dot v (functions μ X i) =
      unweight μ (fun j => ∑ l, X j l * v l) i := by
    simp only [dot,functions,unweight,div_mul_eq_mul_div,← sum_div,mul_comm (v _)]
  simp only [he]
  exact unweight_sq _ _

lemma probe (μ : Weights W) (hs : 0 < s) (hX : Op X c) (hx : ‖X‖^2 ≤ 1)
    (hc : s*c^2 ≤ 1) : Probe μ (functions μ X) s := by
  refine ⟨(functions_energy μ X).trans hx,fun v => ?_⟩
  apply (mul_le_mul_of_nonneg_left ((functions_action μ X v).trans (hX.vector_sq v)) hs.le).trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (length_nn v) hc

lemma matrix_exponential (h : Bounds μ ν R s b d) (hs : 0 < s) {Y : Matrix V I ℝ}
    (hy : Op Y c) (hh : ‖Y‖^2 ≤ 1) (hc : s*c^2 ≤ 1) :
    μ.mean (fun i => exp (exponent d * lengthSq (imageRow ν R (functions ν Y) i))) ≤ exp 1 :=
  h.exponential (probe ν hs hy hh hc)

end Subthree.Frob
