import Subthree.TurnFamily

/-! A sixth power estimate by a cubic evaluation against the third tensor power of the input. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

def cubeRows (x : W → Vec I) := productRows x (liftTwo x)

lemma cube_second (μ : Weights W) (x : W → Vec I) :
    gramMoment μ (cubeRows x) 2 = gramMoment μ x 6 := by
  simp only [cubeRows,gramMoment,product_kernel,lift_kernel,← pow_succ',← pow_mul]

def sixth (μ : Weights W) (A : K → Matrix J I ℝ) (x : W → Vec I) :=
  μ.mean (fun i => ‖output A (x i)*applyAll A (x i)‖^2)

lemma sixth_eq (μ : Weights W) (A : K → Matrix J I ℝ) (x : W → Vec I) :
    sixth μ A x = meanEnergy μ (cubeRows x) (table (SplitBounds.chain (turn A))) := by
  rw [sixth,meanEnergy]
  apply congrArg μ.mean
  funext i
  rw [← linear_norm]
  change _ = ‖linear (SplitBounds.chain (turn A)) (prodVec (x i) (prodVec (x i) (x i)))‖^2
  rw [SplitBounds.chain_eval,turn_eval,output]

theorem SplitBounds.sixth_bound (h : SplitBounds A n D K₁) (hm : gramMoment μ x 6 ≤ M) :
    sixth μ A x ≤ K₁^5*D*√M*n := by
  have hp := (gram_nonneg _ _ _).trans hm
  have ht := (cube_second μ x).le.trans (hm.trans_eq (Real.sq_sqrt hp).symm)
  rw [sixth_eq]
  apply (image_energy h.turn_bounds.chain_op (pow_pos h.pos 3).le
    h.turn_bounds.chain_size (Real.sqrt_nonneg _) ht).trans_eq
  ring

end Localize

end Residual

end Subthree.Frob
