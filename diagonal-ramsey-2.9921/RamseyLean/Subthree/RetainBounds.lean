import Subthree.RetainFamilies

/-! Test increasing integer budgets and decreasing error tolerances on the same subsequence. -/
noncomputable section
namespace Subthree.Ultra
open Real Filter Finset
open scoped Topology RealInnerProductSpace

namespace Retain

theorem schedule {P : ℕ → ℕ → Prop} (h : ∀ m : ℕ, ∀ᶠ i in U, P m i) :
    Retain (fun F => ∀ m, ∀ᶠ i in F, P m i) :=
  all (S := fun m F => ∀ᶠ i in F, P m i) fun m => event (h m)

lemma budget (k : ℕ) (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, k ≤ m+1 ∧ A ≤ (m:ℝ)+1 ∧ allowance m ≤ ε := by
  obtain ⟨m,hm,h₁,h₂⟩ := ((eventually_ge_atTop k).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A)).and
      (allowance_limit.eventually (ge_mem_nhds he)))).exists
  exact ⟨m,by omega,h₁.trans (le_add_of_nonneg_right zero_le_one),h₂⟩

end Retain

end Subthree.Ultra
end

noncomputable section
namespace Subthree.Labels
open Overlaps

lemma Family.enlarge {W I : Type} [Fintype W] [Fintype I] {μ : Weights W}
    {u : W → I → ℝ} {n k l : ℕ} {A B : ℝ} (h : Family μ u n k A) (hk : k ≤ l) (ha : A ≤ B) :
    Family μ u n l B := by
  have h₀ := h.constant
  refine ⟨h.power,h.width.trans_le hk,h₀.trans_le ha,h.size.trans (Nat.mul_le_mul_right _ hk),
    h.nonneg,h.one,fun j => (h.rare j).trans (div_le_div_of_nonneg_right ha (by positivity)),
    fun i => (h.length i).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hk)),?_⟩
  intro S hs p hp
  exact (h.tails S hs p hp).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg p)) p)

end Subthree.Labels
end
