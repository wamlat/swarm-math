import Subthree.ResponsePrior

/-! The rectangular block and the four scalar observables entering the Gaussian test. -/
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

def block (n : ℝ) (F : Matrix I I ℝ) (v : Vec I) := applyAll (D.scaled n F) v

def Q (n : ℝ) (F : Matrix I I ℝ) (v : Vec I) := D.block n F v * (D.block n F v)ᵀ

def linear (n : ℝ) (F : Matrix I I ℝ) (w : W) (v : Vec I) :=
  ⟪x w,D.block n F v * D.e n w⟫

def p (n : ℝ) (F : Matrix I I ℝ) (w : W) (v : Vec I) :=
  ⟪x w,D.Q n F v * x w⟫

def p₂ (n : ℝ) (F : Matrix I I ℝ) (w : W) (v : Vec I) :=
  ‖D.Q n F v * x w‖^2

def energy (n : ℝ) (F : Matrix I I ℝ) (w : W) (v : Vec I) :=
  ‖D.block n F v * D.e n w‖^2

lemma Q_pos (n : ℝ) (F : Matrix I I ℝ) (v : Vec I) : (D.Q n F v).PosSemidef := by
  simpa only [Q,Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (D.block n F v)

lemma p_eq (n : ℝ) (F : Matrix I I ℝ) (w : W) (v : Vec I) :
    D.p n F w v = ‖(D.block n F v)ᵀ * x w‖^2 := by
  rw [← real_inner_self_eq_norm_sq,move_left,Matrix.transpose_transpose,← Matrix.mul_assoc]
  rfl

lemma Q_trace (h : D.Cut n t F) (v : Vec I) : (D.Q n F v).trace ≤ t⁻¹ * ‖v‖^2 := by
  rw [Q,block,trace_action]
  exact action_bound (D.scaled_symm h) h.scaled_op v

lemma p_nn (n : ℝ) (F : Matrix I I ℝ) (w : W) (v : Vec I) : 0 ≤ D.p n F w v :=
  positive_energy (D.Q_pos n F v) _


end Band

end Residual

end Subthree.Frob
