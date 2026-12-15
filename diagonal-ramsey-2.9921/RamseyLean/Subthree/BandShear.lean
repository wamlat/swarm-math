import Subthree.ShearTest

/-! Insert the band observables into a Gaussian shear with an arbitrary linear replacement. -/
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

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

def point (n : ℝ) (w : W) := pairVec (x w) (D.e n w)

def shearBlock (n τ : ℝ) (F : Matrix I I ℝ) (v : Vec I) := τ • D.block n F v

def correction (n τ : ℝ) (F : Matrix I I ℝ) (v : V → Vec I) (H : W → V → ℝ) (w : W) (y : V) :=
  2*τ*(H w y-D.linear n F w (v y))-D.p₂ n F w (v y)

def exponentTest (n τ : ℝ) (F : Matrix I I ℝ) (v : V → Vec I) (H : W → V → ℝ) (w : W) (y : V) :=
  2*τ*H w y+τ^2*D.p n F w (v y)-D.p₂ n F w (v y)

omit [Fintype V] in
lemma corrected_form (n τ : ℝ) (F : Matrix I I ℝ) (v : V → Vec I)
    (H : W → V → ℝ) (w : W) (y : V) :
    ⟪D.point n w, tilt (D.shearBlock n τ F (v y))*D.point n w⟫ +
      D.correction n τ F v H w y = D.exponentTest n τ F v H w y := by
  rw [point,tilt_form]
  simp only [shearBlock,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    real_inner_smul_right,correction,exponentTest,linear,p,Q]
  ring


end Band

end Residual

end Subthree.Frob
