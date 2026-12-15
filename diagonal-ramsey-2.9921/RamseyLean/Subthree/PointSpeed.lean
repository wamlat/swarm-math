import Subthree.PointDistance

/-! An eventual geometric bound on the squared approximation errors gives a summable Cauchy bound. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
open Loeb
variable {F : ℕ → Ω → ℝ} {X : Ω → ℝ}

def speed (n : ℕ) : ℝ := (1/2:ℝ) ^ n

lemma speed_pos (n : ℕ) : 0 < speed n := by unfold speed; positivity

lemma speed_anti : Antitone speed :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma speed_sum : (∑' i, ENNReal.ofReal (speed i + speed i)) ≠ ⊤ := by
  have ht : Summable speed := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => add_nonneg (speed_pos i).le (speed_pos i).le)
    (ht.add ht)]
  exact ENNReal.ofReal_ne_top

def Fast (P : Measure Ω) (F : ℕ → Ω → ℝ) (X : Ω → ℝ) :=
  ∀ᶠ n in atTop, eLpNorm (F n - X) 2 P < ENNReal.ofReal (speed n)

theorem fast_of_second (hF : ∀ n, MemLp (F n) 2 P) (hX : MemLp X 2 P)
    (h : ∀ᶠ n in atTop, second P (F n - X) < speed n ^ 2) : Fast P F X := by
  filter_upwards [h] with n hn
  rw [norm_second ((hF n).sub hX),ENNReal.ofReal_lt_ofReal_iff (speed_pos n)]
  exact (Real.sqrt_lt (integral_nonneg fun _ => sq_nonneg _) (speed_pos n).le).mpr hn

lemma Fast.cauchy (h : Fast P F X) :
    ∃ t, ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eLpNorm (F (n+t) - F (m+t)) 2 P < ENNReal.ofReal (speed N + speed N) := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp h
  refine ⟨t,fun N n m hn hm => ?_⟩
  have he (i : ℕ) (hi : N ≤ i) : eLpNorm (F (i+t) - X) 2 P < ENNReal.ofReal (speed N) :=
    (ht _ (Nat.le_add_left t i)).trans_le
      (ENNReal.ofReal_le_ofReal (speed_anti (hi.trans (Nat.le_add_right i t))))
  rw [← sub_sub_sub_cancel_right (F (n+t)) (F (m+t)) X,
    ENNReal.ofReal_add (speed_pos N).le (speed_pos N).le]
  exact (eLpNorm_sub_le (by norm_num)).trans_lt (ENNReal.add_lt_add (he _ hn) (he _ hm))

end Subthree.Frob.Prefix
