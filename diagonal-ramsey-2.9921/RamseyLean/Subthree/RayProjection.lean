import Subthree.CutCoordinates

/-! One extra dimension suffices to keep the deterministic mean in a correction. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

open Residual.Localize
variable {P Q : Matrix I I ℝ}

def rayProj (v : Vec I) := (‖v‖^2)⁻¹ • Quad.dyad v

lemma dyad_self (v : Vec I) : Quad.dyad v*v = ‖v‖^2 • v := by
  ext i u
  cases u
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Tensor.squares,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [Quad.dyad_entry]
  ring

lemma ray_fix (v : Vec I) : rayProj v*v = v := by
  by_cases hv : v = 0
  · subst v
    rw [Matrix.mul_zero]
  rw [rayProj,Matrix.smul_mul,dyad_self,inv_smul_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))]

lemma ray_proj (v : Vec I) : IsProj (rayProj v) := by
  constructor
  · rw [rayProj,Quad.dyad,Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_transpose]
  · conv_lhs =>
      arg 2
      rw [rayProj,Quad.dyad]
    rw [Matrix.mul_smul,← Matrix.mul_assoc,ray_fix]
    rfl

lemma ray_rank (v : Vec I) : (rayProj v).trace ≤ 1 := by
  rw [rayProj,Matrix.trace_smul,smul_eq_mul,Quad.dyad_trace]
  by_cases hv : ‖v‖^2 = 0
  · simp [hv]
  · rw [inv_mul_cancel₀ hv]

lemma ray_orthogonal {v : Vec I} (h : P*v = 0) : P*rayProj v = 0 := by
  rw [rayProj,Quad.dyad,Matrix.mul_smul,← Matrix.mul_assoc,h,Matrix.zero_mul,smul_zero]

end Slots

end Subthree.Frob
