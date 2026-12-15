import Subthree.WickScaleSlots

/-! Move the row normalization from the covariance of each block to the input vector. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Wick
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B D K I J S T : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype K]
  [Fintype I] [Fintype J] [Fintype S] [Fintype T] [DecidableEq A] [DecidableEq B]
  [DecidableEq D] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {c d : A → A → ℝ}
variable {p q n : ℕ} {P : Matrix K K ℝ} {X b : Vec K} {T : Matrix K K ℝ}

omit [Fintype K] [DecidableEq K] in
lemma eval_scaled {a : ℝ} (ha : 0 < a) (P : Matrix K K ℝ) (X : Vec K) (u : A → K) :
    (√a)^(Fintype.card A) * evaluate (a⁻¹ • P) X u = evaluate P (√a • X) u := by
  rw [evaluate,evaluate,← shifted_scale]
  have he (i j : K) : (√a)^2 * -(a⁻¹ • P) i j = -P i j := by
    rw [Real.sq_sqrt ha.le,Matrix.smul_apply,smul_eq_mul,mul_neg,mul_inv_cancel_left₀ ha.ne']
  simp only [he]
  rfl

omit [Fintype K] [DecidableEq K] in
lemma eval_vector {a : ℝ} (ha : 0 < a) (P : Matrix K K ℝ) (X : Vec K) (u : Fin p → K) :
    (√a)^p * evaluate (a⁻¹ • P) X u = evaluate P (√a • X) u := by
  simpa only [Fintype.card_fin] using eval_scaled ha P X u

omit [Fintype K] [DecidableEq K] in
lemma eval_matrix {a : ℝ} (ha : 0 < a) (P : Matrix K K ℝ) (X : Vec K) (u : Fin q → K × K) :
    (√a)^q * evaluate ((√a)⁻¹ • P) X (doubledSlots u) =
      evaluate P (√(√a) • X) (doubledSlots u) := by
  have h := eval_scaled (Real.sqrt_pos.mpr ha) P X (doubledSlots u)
  rwa [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg _)] at h

end Chaos

end Subthree.Frob.Residual.Retain
