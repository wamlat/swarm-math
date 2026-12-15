import Subthree.RegularCovariance

/-! Average the Gaussian entropy bill over the rows before summing over the chosen columns. -/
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

def budget (K ε t A m : ℝ) := K^2/(2*ε) + t*A^2 + 1 + Shape.charge K ε t A * (K^2*m)

lemma bill_mean (h : Quad.Fit μ x n A B) {S : Shape I} (hs : S.Safe K ε)
    (ht : 0 ≤ t) (he : 0 < ε) :
    μ.mean (fun i => S.bill t (x i)) ≤ budget K ε t A ‖Quad.momentMatrix μ x‖ := by
  refine (μ.mean_mono fun i => hs.bound (h.length i) ht he).trans ?_
  rw [Weights.mean_add,Weights.mean_const,Weights.mean_scale]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (Quad.action_mean μ x _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hs.size 2) (norm_nonneg _))

theorem joint_bound (h : ProductBound μ ν L b) (hx : Quad.Fit μ x n A B)
    {S : V → Shape I} (hs : ∀ y, (S y).Safe K ε) (ht : 0 ≤ t) (he : 0 < ε)
    {k : V → ℝ} (hk : ∀ y, k y = 0 ∨ k y = 1) :
    μ.mean (fun i => ν.mean (fun y => L i y * (k y * exp (t * (S y).form (x i))))) ≤
      b * (1 + ν.mean k * budget K ε t A ‖Quad.momentMatrix μ x‖) := by
  refine (joint h x S ht hk).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) h.pos.le)
  rw [μ.mean_comm ν (fun i y => k y * (S y).bill t (x i)),← Weights.mean_right]
  apply ν.mean_mono
  intro y
  rw [Weights.mean_scale]
  exact mul_le_mul_of_nonneg_left (bill_mean hx (hs y) ht he)
    (by rcases hk y with h|h <;> simp [h])

end Normal
end Subthree.Ent
