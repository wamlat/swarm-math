import Subthree.LikelihoodExtremePower

/-! A power index depending only on the norm bound and tolerance suffices in every dimension. -/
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

theorem spectrum_test (L : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, ∀ X : Sample, X.negative < 1 → X.traceGap k < 1 → ‖X.matrix‖ ≤ L →
      ∀ i, X.a i ≤ 1+ε := by
  have ho : 1 < 1+ε := by linarith
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((1+2*L^2)/ε) ho
  refine ⟨k,?_⟩
  intro X hn ht hl i
  by_contra! hi
  have hp : (1+ε)^k ≤ (X.a i)^(2*k+2) :=
    (pow_le_pow_right₀ ho.le (by omega : k ≤ 2*k+2)).trans
      (pow_le_pow_left₀ (zero_le_one.trans ho.le) hi.le _)
  have h₁ := (div_lt_iff₀ he).mp (hk.trans_le hp)
  rw [mul_comm _ ε] at h₁
  exact (X.extreme_power k hn ht hl i).not_ge
    (h₁.le.trans (mul_le_mul_of_nonneg_right (by linarith only [hi] : ε ≤ X.a i - 1)
      (pow_nonneg ((zero_le_one.trans ho.le).trans hi.le) _)))

end Chaos

end Subthree.Frob.Residual.Retain
