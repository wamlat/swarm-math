import Subthree.DisplacementBill

/-! A shear test for a general rectangular family, with the full signed correction charged in trace norm. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b s : ℝ}
  {h : W → ℝ} {k : V → ℝ}

variable {w : W → V → ℝ} {a c d : ℝ}

def payoffCost (μ : Weights W) (ν : Weights V) (w : W → V → ℝ) (s : ℝ)
    (z : W → Vec (I ⊕ J)) (B : V → Matrix I J ℝ) (D : W → V → ℝ) :=
  μ.mean (fun i => ν.mean fun j => xlog (w i j)) +
  ν.mean (fun j => ‖B j‖^2) + 4*s*μ.mean (fun i => ‖z i‖^2) +
  2*s*μ.mean (fun i => ν.mean fun j => w i j * ‖tilt (B j)*z i‖^2) +
  4*s*nuclear (encode μ ν D)

theorem shear_test (hp : ProductBound μ ν L b) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hh : ∀ i, 0 ≤ h i) (hk : ∀ j, 0 ≤ k j)
    (z : W → Vec (I ⊕ J)) (B : V → Matrix I J ℝ) (D : W → V → ℝ)
    (hw : MarginalCap μ ν w)
    (he : ∀ i j, w i j = weightAt s (h i) (k j) (⟪z i,tilt (B j)*z i⟫ + D i j)) :
    μ.mean (fun i => ν.mean fun j => L i j * w i j) ≤
      b * (1 + payoffCost μ ν w s z B D) := by
  choose S hS hF using fun j => shear_shape (B j)
  have hf (j : V) : 0 ≤ (S j).feeSum := by rw [hF]; positivity
  have hu := displacement_bill hw hs z S hf
  simp only [hS,hF,div_eq_mul_inv,Weights.mean_right] at hu
  apply (corrected_gaussian hp hb hs hh hk z S D hw
    (fun i j => by rw [Shape.form,hS]; exact he i j)).trans
  apply mul_le_mul_of_nonneg_left _ hb
  apply add_le_add le_rfl
  unfold payoffCost
  apply add_le_add _ le_rfl
  linarith only [hu]

end Normal
end Subthree.Ent
