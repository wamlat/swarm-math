import Subthree.LikelihoodFiniteReadings

/-! The folded test agrees on the box. Off the box its discrepancy is at most an arbitrarily small multiple of the coordinate energy. -/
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

lemma box_agreement (hL : 0 ≤ L) (hM : 1 ≤ M) {D : Finset ℕ} {u : ℕ → ℝ}
    (hu : readingEnergy D u ≤ M) :
    ∀ d ∈ D, u d = substitute L M u d := by
  intro d hd
  have hp : 0 < M := zero_lt_one.trans_le hM
  symm
  apply local_reading hL hp
  apply le_of_sq_le_sq _ hp.le
  rw [sq_abs]
  have hh : (u d)^2 ≤ readingEnergy D u :=
    single_le_sum (f := fun k => (u k)^2) (fun _ _ => sq_nonneg _) hd
  exact (hh.trans hu).trans (by nlinarith)

lemma box_error (hL : 0 ≤ L) (hf : Poly f) {φ : ℝ → ℝ} (hφ : BoundedTest φ) :
    ∃ D : Finset ℕ, ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∀ s τ u,
      |φ (f s τ u) - φ (f s τ (substitute L M u))| ≤ δ * readingEnergy D u := by
  obtain ⟨D,hd⟩ := hf.finite_readings
  obtain ⟨C,hc⟩ := hφ.2
  refine ⟨D,?_⟩
  intro δ hδ
  have hC := (abs_nonneg _).trans (hc 0)
  let M := 2*C/δ + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  refine ⟨M,zero_lt_one.trans_le hM,?_⟩
  intro s τ u
  rcases le_total (readingEnergy D u) M with hu|hu
  · rw [← hd s τ u _ (box_agreement hL hM hu),sub_self,abs_zero]
    exact mul_nonneg hδ.le (reading_energy_nn _ _)
  apply (abs_sub _ _).trans
  apply (add_le_add (hc _) (hc _)).trans
  rw [← two_mul,← div_le_iff₀' hδ]
  exact (le_add_of_nonneg_right zero_le_one).trans hu

end Chaos

end Subthree.Frob.Residual.Retain
