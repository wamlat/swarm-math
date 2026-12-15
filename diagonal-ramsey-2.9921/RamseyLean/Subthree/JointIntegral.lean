import Subthree.JointCharge

/-! Integrate the simultaneous corrected Gaussian likelihoods against the product entropy inequality. -/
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

def invoice (w r : ℝ) := xlog w + w*r

omit [DecidableEq J] in
theorem joint_integral (hp : ProductBound μ ν L b) (hs : 0 ≤ s)
    (hh : ∀ i, 0 ≤ h i) (hk : ∀ j, 0 ≤ k j)
    (x : W → Vec I) (S : V → Shape I) (u : W → Vec J) (v : V → Vec J) :
    let w := fun i j => weightAt s (h i) (k j) ((S j).form (x i) + ⟪u i,v j⟫)
    μ.mean (fun i => ν.mean (fun j => L i j * w i j)) ≤
      b * (1 + μ.mean (fun i => ν.mean fun j =>
        invoice (w i j) (expense s (x i) (S j) (u i) (v j)))) := by
  apply ProductBound.integral hp (γ := (stdLaw I).prod (stdLaw J))
    (F := fun i => rowDensity s (h i) (x i) (u i))
    (G := fun j => colDensity s (k j) (S j) (v j))
  · intro i z
    exact mul_nonneg (hh i) (mul_nonneg (exp_pos _).le (exp_pos _).le)
  · intro j z
    exact mul_nonneg (hk j) (mul_nonneg ((S j).density_nn _) (exp_pos _).le)
  exact fun i j => paid_joint _ _ _ _ _ _ hs

end Normal
end Subthree.Ent
