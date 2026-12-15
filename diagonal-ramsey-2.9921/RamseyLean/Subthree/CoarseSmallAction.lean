import Subthree.CoarseBoundedAction

/-! Combine the second moment bound and the exponential column test by Cauchy–Schwarz. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
namespace Sections
open Ent (action)
variable {p q : ℕ} {D H a : ℝ} {L : W → V → ℝ} {f g : V → ℝ}

def unitCost (a b H : ℝ) (p : ℕ) := √b * √(boundedCost a H ((p-1)*2))

lemma small_action (ht : Weighted.Tests μ ν L a H) (ho : Weighted.Op μ ν L b)
    (ha : 0 < a) (hb : 0 ≤ b) (hp : 1 ≤ p) (f : V → ℝ) :
    out μ ν L p (fun v => small (f v)) ≤ unitCost a b H p * scale ν p f := by
  let F := action ν L (fun v => small (f v))
  have hu := (ho (fun v => small (f v))).trans (mul_le_mul_of_nonneg_left
    (ν.mean_mono fun v => small_sq (p := p) (f v)) hb)
  have hv : μ.mean (fun w => (F w^(p-1))^2) ≤ boundedCost a H ((p-1)*2) := by
    have he : Even ((p-1)*2) := ⟨_,mul_two _⟩
    simpa only [F,he.pow_abs,← pow_mul] using
      bounded_output ht ha f ((p-1)*2)
  have hc := Variation.cs μ F (fun w => F w^(p-1))
  simp only [← pow_succ',Nat.sub_add_cancel hp] at hc
  have hr : 0 ≤ boundedCost a H ((p-1)*2) :=
    (μ.mean_nonneg fun _ => sq_nonneg _).trans hv
  apply le_of_sq_le_sq _ (by unfold unitCost scale; positivity)
  apply hc.trans
  rw [unitCost,scale,mul_pow,mul_pow,Real.sq_sqrt hb,Real.sq_sqrt hr,
    Real.sq_sqrt (ν.mean_nonneg fun _ => weight_nn _ _),mul_right_comm]
  exact mul_le_mul hu hv (μ.mean_nonneg fun _ => sq_nonneg _)
    (mul_nonneg hb (ν.mean_nonneg fun _ => weight_nn _ _))

end Sections

end Subthree.Frob.Residual.Retain
