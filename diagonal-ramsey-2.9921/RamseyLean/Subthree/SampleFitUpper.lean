import Subthree.SampleFitLower

/-! One extra binary label on each side controls the four-cycle average of the residual. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}
variable {c : L → Column ν} {T : W → V → ℝ}
open Frob.Residual.Retain.Chaos (clipped clipped_mem clip_distance)
variable {K P H : W → V → ℝ} {a ε : ℝ}

def signs (p : W → Bool) (q : V → Bool) (x : W) (y : V) := spin (p x) * spin (q y)

lemma choose_signs (μ : Weights W) (ν : Weights V) (hM : 0 ≤ M)
    (K : W → V → ℝ) (hP : ∀ x y, P x y ∈ Set.Icc (0:ℝ) M) :
    ∃ (p : W → Bool) (q : V → Bool), box μ ν (capped M K-P) ≤
      M^3 * bracket μ ν (capped M K-P) (signs p q) :=
  box_signs μ ν hM (residual_range (fun _ _ => clipped_mem hM _) hP)

lemma signs_bound (hM : 0 ≤ M) (K : W → V → ℝ) {p : W → Bool} {q : V → Bool}
    (hs : box μ ν (capped M K-P) ≤ M^3 * bracket μ ν (capped M K-P) (signs p q))
    (ha : 0 < a) {b : ℝ} (hp : risk μ ν (capped M K) P ≤ b+a^2)
    (hl : b-a^2 ≤ risk μ ν (capped M K) (move M a P (signs p q))) :
    box μ ν (capped M K-P) ≤ M^3 * (a * (2+1^2)) := by
  apply hs.trans
  refine mul_le_mul_of_nonneg_left (direction_bound (fun _ _ => clipped_mem hM _) ?_ ha hp hl)
    (by positivity)
  intro x y
  simp only [signs,abs_mul,spin_abs,mul_one,le_refl]

end Subthree.Labels.Samples
