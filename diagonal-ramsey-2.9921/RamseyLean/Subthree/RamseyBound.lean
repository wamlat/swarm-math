import Subthree.RamseyThreshold
import Subthree.RunDeletionConclusion

/-! The asymptotic diagonal Ramsey bound with no graph or probability hypotheses. -/
noncomputable section
namespace Subthree
open Overlaps Filter Real

theorem ramsey_conclusion : Conclusion := by
  apply of_deletion_tests
  intro s P hp R E F Z hs
  exact hs.deletion_tests

/-- The least forcing number is eventually strictly below the stated power. -/
theorem ramsey_29921 :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (ramseyNumber k k : ℝ) < (2.9921 : ℝ)^k :=
  ramsey_conclusion.bound

/-- The identical strict comparison using only integers. -/
theorem ramsey_29921_nat :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ramseyNumber k k * 10000^k < 29921^k := by
  obtain ⟨N,hN⟩ := ramsey_29921
  exact ⟨N,fun k hk => (scaled_iff k _).mp (hN k hk)⟩

theorem ramsey_root_limsup :
    limsup (fun k : ℕ => (ramseyNumber k k : ℝ) ^ (1/(k:ℝ))) atTop ≤
      exp (2*0.547979446) :=
  ramsey_conclusion.1

end Subthree
