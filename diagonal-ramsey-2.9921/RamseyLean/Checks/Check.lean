import Subthree.RamseyBound

open Overlaps Filter

#print Overlaps.Forces
#print Overlaps.ramseyNumber
#print Subthree.Conclusion
#print Subthree.ramsey_conclusion
#print Subthree.ramsey_29921
#print Subthree.ramsey_29921_nat
#check Subthree.ramsey_root_limsup
#print axioms Subthree.ramsey_conclusion
#print axioms Subthree.ramsey_29921
#print axioms Subthree.ramsey_29921_nat
#print axioms Subthree.ramsey_root_limsup

example : ∀ᶠ k : ℕ in atTop, (ramseyNumber k k : ℝ) < ((29921 : ℝ) / 10000)^k := by
  rw [show ((29921 : ℝ) / 10000) = 2.9921 by norm_num]
  exact eventually_atTop.mpr Subthree.ramsey_29921

example : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    ∃ r : ℕ, IsLeast {m : ℕ | ∀ G : SimpleGraph (Fin m),
      (∃ X, G.IsNClique k X) ∨ (∃ X, G.IsNIndepSet k X)} r ∧
      r * 10000 ^ k < 29921 ^ k := by
  obtain ⟨N,h⟩ := Subthree.ramsey_29921_nat
  exact ⟨N,fun k hk => ⟨ramseyNumber k k,
    ⟨ramsey_forces k k, fun _ hg => ramsey_le hg⟩,h k hk⟩⟩
