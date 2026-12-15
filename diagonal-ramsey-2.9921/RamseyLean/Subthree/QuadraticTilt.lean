import Subthree.ShapeCoordinates

/-! Use the Gaussian test for every pair of a row vector and a column covariance, with an arbitrary indicator on the columns. -/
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

namespace Shape
variable (S : Shape I)

def form (x : Vec I) := ⟪x,S.mat * x⟫
def bill (t : ℝ) (x : Vec I) :=
  exp (t * S.form x) * (t * S.form x + (S.feeSum + t * ‖x + S.mat * x‖^2))

lemma paid (ht : 0 ≤ t) (x : Vec I) :
    Cost (stdLaw I) (fun z => slide (shiftVector t x) z * S.density z)
      (exp (t * S.form x)) (S.bill t x) := by
  have h := S.cost (shiftVector t x)
  simp only [S.gain_eq x ht,S.rent_eq x ht] at h
  exact h

lemma masked (ht : 0 ≤ t) (x : Vec I) {k : ℝ} (hk : k = 0 ∨ k = 1) :
    Cost (stdLaw I) (fun z => slide (shiftVector t x) z * (k * S.density z))
      (k * exp (t * S.form x)) (k * S.bill t x) := by
  simp_rw [mul_left_comm (slide _ _) k]
  exact (S.paid ht x).indicator hk

end Shape

theorem joint (h : ProductBound μ ν L b)
    (x : W → Vec I) (S : V → Shape I) (ht : 0 ≤ t)
    {k : V → ℝ} (hk : ∀ y, k y = 0 ∨ k y = 1) :
    μ.mean (fun i => ν.mean (fun y => L i y * (k y * exp (t * (S y).form (x i))))) ≤
      b * (1 + μ.mean (fun i => ν.mean (fun y => k y * (S y).bill t (x i)))) := by
  apply ProductBound.integral h (γ := stdLaw I) (F := fun i => slide (shiftVector t (x i)))
    (G := fun y z => k y * (S y).density z)
  · exact fun _ _ => (exp_pos _).le
  · intro y z
    exact mul_nonneg (by rcases hk y with h|h <;> simp [h]) ((S y).density_nn _)
  exact fun i y => (S y).masked ht (x i) (hk y)

end Normal
end Subthree.Ent
