import Subthree.SamplingConcentration

/-! Track errors after multiplication by an arbitrary exponential in the number of short-clique rounds. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ} {a b : ℝ}

lemma ell_rounds (n : ℕ) : ell n ≤ (rounds n:ℝ) :=
  (le_self_pow₀ (ell_one n) (by decide : 2 ≠ 0)).trans (rounds_range n).1

lemma ell_limit : Tendsto ell atTop atTop :=
  tendsto_atTop_mono (f := fun n : ℕ => log n)
    (fun _ => le_add_of_nonneg_left zero_le_one)
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

lemma rounds_limit : Tendsto (fun n => (rounds n:ℝ)) atTop atTop :=
  tendsto_atTop_mono ell_rounds ell_limit

def Tiny (f : ℕ → ℝ) :=
  ∀ A : ℝ, Tendsto (fun n => exp (A * rounds n) * f n) atTop (𝓝 0)

lemma Tiny.zero (hf : Tiny f) : Tendsto f atTop (𝓝 0) := by
  simpa only [zero_mul,exp_zero,one_mul] using hf 0

lemma Tiny.const (hf : Tiny f) (c : ℝ) : Tiny (fun n => c*f n) := by
  intro A
  simpa only [mul_left_comm c,mul_zero] using (hf A).const_mul c

lemma Tiny.add (hf : Tiny f) (hg : Tiny g) : Tiny (fun n => f n + g n) := by
  intro A
  simpa only [mul_add,add_zero] using (hf A).add (hg A)

lemma Tiny.smaller (hg : Tiny g) (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ g n) : Tiny f := by
  intro A
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg A)
  · exact h.mono fun _ hh => mul_nonneg (exp_pos _).le hh.1
  exact h.mono fun _ hh => mul_le_mul_of_nonneg_left hh.2 (exp_pos _).le


end Rates

end Subthree
