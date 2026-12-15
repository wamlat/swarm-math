import Subthree.JointIntegral

/-! Only values on the positive support of the product law affect the Gaussian inequality. -/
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

open Residual
variable {w : W → V → ℝ}

omit [DecidableEq J] in
theorem joint_support (hp : ProductBound μ ν L b) (hs : 0 ≤ s)
    (hh : ∀ i, 0 ≤ h i) (hk : ∀ j, 0 ≤ k j)
    (x : W → Vec I) (S : V → Shape I) (u : W → Vec J) (v : V → Vec J)
    (he : ∀ i j, 0 < μ.mass i → 0 < ν.mass j →
      w i j = weightAt s (h i) (k j) ((S j).form (x i) + ⟪u i,v j⟫)) :
    μ.mean (fun i => ν.mean (fun j => L i j * w i j)) ≤
      b * (1 + μ.mean (fun i => ν.mean fun j =>
        invoice (w i j) (expense s (x i) (S j) (u i) (v j)))) := by
  let w' := fun i j => weightAt s (h i) (k j) ((S j).form (x i) + ⟪u i,v j⟫)
  have hm (f : W → V → ℝ → ℝ) :
      μ.mean (fun i => ν.mean fun j => f i j (w i j)) =
      μ.mean (fun i => ν.mean fun j => f i j (w' i j)) := by
    apply Residual.agree
    intro i hi
    apply Residual.agree
    intro j hj
    exact congrArg (f i j) (he i j hi hj)
  rw [hm (fun i j t => L i j*t),
    hm (fun i j t => invoice t (expense s (x i) (S j) (u i) (v j)))]
  exact joint_integral hp hs hh hk x S u v

end Normal
end Subthree.Ent
