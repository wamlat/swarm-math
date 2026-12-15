import Subthree.LikelihoodSineMultiplier

/-! Choose frequencies separately for each measurement so the bounded substitutes agree with the readings on a fixed box. -/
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

def frequency (L M : ℝ) (d : ℕ) := min (rate (readSize L d)/4) M⁻¹

def substitute (L M : ℝ) (u : ℕ → ℝ) := fun d => folded (frequency L M d) (u d)

lemma frequency_pos (hL : 0 ≤ L) (hM : 0 < M) (d : ℕ) : 0 < frequency L M d := by
  have ht := rate_pos (size_nn hL d)
  unfold frequency
  positivity

lemma local_reading (hL : 0 ≤ L) (hM : 0 < M) {u : ℕ → ℝ} {d : ℕ} (hu : |u d| ≤ M) :
    substitute L M u d = u d := by
  apply folded_eq (frequency_pos hL hM d)
  apply (mul_le_mul_of_nonneg_left hu (frequency_pos hL hM d).le).trans
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le).trans_eq (inv_mul_cancel₀ hM.ne')

lemma folded_multiplier (hL : 0 ≤ L) (hM : 0 < M) (d : ℕ) :
    Multiplier L (fun _ _ u => substitute L M u d) := by
  have he : 4*frequency L M d ≤ rate (readSize L d) := by
    rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 4)]
    exact min_le_left _ _
  exact (sine_multiplier hL (frequency_pos hL hM d).le d he).continuous hL
    (φ := fun x => Real.arcsin x / frequency L M d) (by fun_prop)

theorem Poly.folded (hf : Poly f) (hL : 0 ≤ L) (hM : 0 < M) :
    Multiplier L (fun s τ u => f s τ (Chaos.substitute L M u)) :=
  hf.substitute (v := fun d => Chaos.folded (frequency L M d)) (folded_multiplier hL hM)

end Chaos

end Subthree.Frob.Residual.Retain
