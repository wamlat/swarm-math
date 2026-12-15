import Subthree.FamilyExpectation

/-! The score weights cancel. Average the remaining product first on rows and then on columns. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

lemma block_mul (hn : 0 ≤ n) (F : Matrix I I ℝ) (w : W) (v : Vec I) :
    D.block n F v * D.e n w = applyAll (D.cut n F) v * D.z w := by
  ext i j
  cases j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro l _
  rw [block,applyAll,applyAll,Matrix.of_apply,Matrix.of_apply,← D.rescale hn F l,
    Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,e,Tensor.vec,Matrix.of_apply]
  ring

lemma energy_bound (h : D.Cut n t F) {δ : ℝ} (hd : 0 ≤ δ) (hg : ∀ l, D.value l ≤ δ)
    (hb : 0 ≤ b) {v : V → Vec I} (hv : Variance ν v (b/n)) :
    μ.mean (fun w => ν.mean (fun y => D.energy n F w (v y))) ≤ δ*(b*n*D.mass) := by
  simp only [energy,D.block_mul h.power.le]
  rw [Weights.mean_comm]
  apply (ν.mean_mono (fun y => (D.z_variance hd hg).measure (applyAll (D.cut n F) (v y)))).trans
  rw [Weights.mean_scale]
  apply mul_le_mul_of_nonneg_left _ hd
  apply (mean_family v hv _).trans
  rw [← trace_sumGram]
  have hn := h.power
  apply (mul_le_mul_of_nonneg_left h.trace (div_nonneg hb hn.le)).trans_eq
  field_simp

lemma linear_eq (hn : 0 ≤ n) (F : Matrix I I ℝ) (w : W) (v : Vec I) :
    D.linear n F w v = ∑ l, D.z w l () * ⟪x w,D.cut n F l * v⟫ := by
  rw [linear,D.block_mul hn,family_linear]


end Band

end Residual

end Subthree.Frob
