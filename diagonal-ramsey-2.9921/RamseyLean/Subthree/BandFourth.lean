import Subthree.MixedPowerBound

/-! An eighth overlap moment on each side controls the fourth moment of the positive quadratic term. -/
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

lemma p_lift (n : ℝ) (F : Matrix I I ℝ) (w : W) (v : Vec I) :
    D.p n F w v = ⟪liftTwo x w,liftFamily (D.scaled n F) * box (Equiv.refl _) v v⟫ := by
  rw [← flat_inner (Equiv.refl _),liftTwo,box_flat]
  change _ = ⟪_,Quad.flatten _⟫
  rw [lift_dyad,move_right,Matrix.transpose_transpose]
  rfl

lemma p_fourth (h : D.Cut n t F) (ht : 1 ≤ t) (ν : Weights V) (v : V → Vec I) :
    μ.mean (fun w => ν.mean (fun y => D.p n F w (v y)^4)) ≤
      √(gramMoment μ x 8)*√(gramMoment ν v 8) := by
  have ho : Op (liftFamily (D.scaled n F)) 1 :=
    Op.weaken (family_op (D.scaled_symm h) h.scaled_op (inv_pos.mpr h.level).le)
      (inv_le_one_of_one_le₀ ht)
  have he := mixed_power μ ν (liftTwo x) (liftTwo v) ho 4
  simp only [gramMoment,lift_kernel,← pow_mul] at he
  simp only [D.p_lift]
  exact he


end Band

end Residual

end Subthree.Frob
