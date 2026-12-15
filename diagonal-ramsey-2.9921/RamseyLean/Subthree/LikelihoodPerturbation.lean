import Subthree.RunTypicalTilts

/-! A dimension independent bound for differences of fixed positive powers in Frobenius norm. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}
variable {l : Filter Sample} {Y : Matrix I I ℝ}

structure ClampLimit (l : Filter Sample) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  size : ∀ᶠ X in l, ‖X.v‖ ≤ L ∧ ‖X.matrix‖ ≤ L
  distance : Tendsto (fun X => ‖X.matrix-X.capped.matrix‖) l (𝓝 0)

lemma power_perturb (ht : ‖T‖ ≤ L) (hy : ‖Y‖ ≤ L) (k : ℕ) :
    ‖T^(k+1)-Y^(k+1)‖ ≤ ((k:ℝ)+1)*L^k*‖T-Y‖ := by
  have hl := (norm_nonneg _).trans ht
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ T (k+1),pow_succ Y (k+1)]
    have he : T^(k+1)*T-Y^(k+1)*Y =
        (T^(k+1)-Y^(k+1))*T + Y^(k+1)*(T-Y) := by
      rw [Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel]
    rw [he]
    apply (norm_add_le _ _).trans
    have hh := (frobenius_power Y k).trans (pow_le_pow_left₀ (norm_nonneg _) hy _)
    apply le_trans (add_le_add ((op_of_frob _ _).trans
      (mul_le_mul ih ht (norm_nonneg _) (by positivity)))
      ((op_of_frob _ _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))))
    push_cast
    exact le_of_eq (by ring)

end Chaos

end Subthree.Frob.Residual.Retain
