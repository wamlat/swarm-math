import Subthree.LinearStatistic

/-! A finite response inequality with the leading cost and both errors separated. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b t : ℝ}

variable {x : W → Vec I} {A K n B ε : ℝ}

def fixedCost (b p K ε : ℝ) := √p + b*(2 + K^2/(2*ε))

def variableCost (b K ε t A m d : ℝ) :=
  b*(Shape.charge K ε t A * (K^2*m)) + Poisson.φ (t*(K*A^2)) * d

lemma trial {p : ℝ} (hp : 0 ≤ p) (hop : Weighted.Op μ ν L p)
    (h : ProductBound μ ν L b) (hx : Quad.Fit μ x n A B) (ha : 1 ≤ A)
    {S : V → Shape I} (hk : 0 ≤ K) (hs : ∀ y, (S y).Safe K ε) (ht : 0 ≤ t) (he : 0 < ε)
    {k : V → ℝ} (hc : ∀ y, k y = 0 ∨ k y = 1) :
    t * (Quad.statistic μ ν L x (fun y => (S y).mat) k - b*A^2 * ν.mean k) ≤
      fixedCost b p K ε +
        variableCost b K ε t A ‖Quad.momentMatrix μ x‖ (Quad.defect μ ν L x) := by
  have hc' (y) : |k y| ≤ 1 := by rcases hc y with h|h <;> simp [h]
  have hu := (hx.lower ha hp hop hk (fun y => (hs y).size) hc' ht).trans
    (joint_bound h hx hs ht he hc)
  have hv : ν.mean k ≤ 1 := ν.mean_le fun y => (le_abs_self _).trans (hc' y)
  have hb := h.pos
  have hw := mul_le_mul_of_nonneg_left hv (by unfold Shape.charge; positivity :
    0 ≤ b*(K^2/(2*ε) + 1 + Shape.charge K ε t A * (K^2*‖Quad.momentMatrix μ x‖)))
  unfold budget at hu
  unfold fixedCost variableCost
  linarith only [hu,hw]

end Normal
end Subthree.Ent
