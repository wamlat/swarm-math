module

public import Overlaps.Ramsey

/-! Self-contained statement. The type of this theorem uses only Lean and mathlib
definitions. The constants are given as exact ratios of integers. -/

public section

theorem Overlaps.ramsey :
    ∃ N : ℕ, ∀ k l : ℕ, 0 < k → 0 < l → N ≤ k + l →
      ∃ r : ℕ, IsLeast {n : ℕ | ∀ G : SimpleGraph (Fin n),
          (∃ X, G.IsNClique k X) ∨ (∃ X, G.IsNIndepSet l X)} r ∧
        (r : ℝ) < Real.exp ((114254 / 100000 : ℝ) * Real.sqrt ((k : ℝ) * l)) ∧
        Real.exp ((114254 / 100000 : ℝ) * Real.sqrt ((k : ℝ) * l)) <
          (3135 / 1000 : ℝ) ^ Real.sqrt ((k : ℝ) * l) := by
  obtain ⟨N, hN⟩ := Overlaps.eventual_ramsey
  refine ⟨N, ?_⟩
  intro k l hk hl hn
  refine ⟨Overlaps.ramseyNumber k l, ⟨Overlaps.ramsey_forces k l, ?_⟩, ?_⟩
  · intro n h
    exact Overlaps.ramsey_le h
  · rw [show (114254 / 100000 : ℝ) = 1.14254 by norm_num,
        show (3135 / 1000 : ℝ) = 3.135 by norm_num]
    exact hN k l hk hl hn
