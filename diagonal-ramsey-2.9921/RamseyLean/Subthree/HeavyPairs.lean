import Subthree.HeavyInduction

/-! A separated tuple avoids every large pair. This allows repeats whenever the repeated pair is itself light. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

def apart (μ : Weights W) (u : W → L → ℝ) (n : ℕ) (l q : L) :=
  μ.mean (fun x => u x l * u x q) < barrier n 2

def separated (μ : Weights W) (u : W → L → ℝ) (n : ℕ) (a : Fin d → L) :=
  fits (apart μ u n) a

lemma separated_empty (μ : Weights W) (u : W → L → ℝ) (n : ℕ) :
    large μ u n 2 (apart μ u n) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨_,h,hb⟩ := mem_filter.mp ha
  have hl := h 0 1 (by decide)
  unfold frequency monomial at hb
  simp only [Fin.prod_univ_two] at hb
  exact hl.not_ge hb

lemma cutoff_barrier (C : ℝ) :
    ∀ᶠ n in atTop, cutoff C C n ≤ (n:ℝ) * barrier n 2 := by
  filter_upwards [Rates.ell_limit.eventually (eventually_ge_atTop (1 + unitCost C C)),
    eventually_gt_atTop (0:ℕ)] with n hc hn
  rw [barrier_step hn (by decide : 0 < 1),barrier,Nat.sub_self,mul_zero,pow_zero,pow_one,
    cutoff,max_self,mul_one_div,← mul_div_assoc,sq]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Rates.ell_pos n).le) (Nat.cast_nonneg _)

end Subthree.Labels
