import Subthree.BiasRecursion

/-! The first moment is rigid by its growth bound. At every higher order the next moment gives the required bound. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {M K : ℕ → ℝ → ℝ}

theorem Recursion.flat (h : Recursion M K) (hn : ∀ r t, 0 ≤ M r t)
    (hs : Small (M 1)) (hb : ∀ r, Below (M r) (M (r+1))) (r : ℕ) : Flat (M r) := by
  have h0 : Flat (K 0) := by
    have hq : QuadForm (M 1) := h.first.symm ▸ h.coefficients 0
    rw [← h.first]
    exact hq.rigid (hn 1) hs
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero => exact fun t => (h.base t).trans (h.base 0).symm
    | succ n =>
      have hq : QuadForm (M (n+1)) :=
        h.quadratic n fun j hj => Or.inl (ih j (Nat.lt_succ_of_le hj))
      have hnxt : QuadForm (M (n+1+1)) := by
        apply h.quadratic
        intro j hj
        rcases hj.eq_or_lt with rfl|hl
        · rw [Nat.sub_self]
          exact Or.inr ⟨h0,hq⟩
        exact Or.inl (ih j hl)
      exact hq.rigid (hn _) ((hb _).small hnxt)

end Subthree.Frob.Loeb.Bias
