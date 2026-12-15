import Subthree.BandFourth

/-! Expand the compressed linear term into its weighted kernel sum. -/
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

lemma cut_bilinear (hf : IsProj F) (n : ℝ) (l : I × I) (w : W) (v : Vec I) :
    ⟪x w, D.cut n F l * v⟫ =
      n * μ.mean (fun j => D.z j l () * (⟪x j,F*x w⟫ * ⟪x j,F*v⟫)) := by
  rw [cut,compress,real_inner_comm,Matrix.mul_assoc,Matrix.mul_assoc,
    move_left,hf.symm,uncut,Matrix.smul_mul,real_inner_smul_left,Quad.cov_form]

lemma linear_expansion (hn : 0 ≤ n) (hf : IsProj F) (w : W) (v : Vec I) :
    D.linear n F w v =
      n * μ.mean (fun j => (⟪x j,F*x w⟫ * kernel D.z w j) * ⟪x j,F*v⟫) := by
  rw [D.linear_eq hn]
  simp only [D.cut_bilinear hf,kernel,entries (D.z w),mul_sum,sum_mul,Labels.mean_fin]
  apply sum_congr rfl
  intro l _
  simp only [← Weights.mean_scale]
  apply congrArg μ.mean
  funext i
  ring

omit [Fintype W] [DecidableEq I] [DecidableEq W] in
lemma projected_kernel (x : W → Vec I) (hf : IsProj F) (w j : W) :
    kernel (fun i => F*x i) w j = ⟪x j,F*x w⟫ := by
  rw [kernel,real_inner_comm,move_left,← Matrix.mul_assoc,hf.gram]


end Band

end Residual

end Subthree.Frob
