import Subthree.LoebExpPower

/-! Two elementary bounds control the error of the exponential approximation on either side of a threshold. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
variable {a b x y t : ℝ} {m n : ℕ}

def ExpSum.Good (P : ExpSum) :=
  ∀ x : ℝ, 0 ≤ x → (P.eval x ∈ Set.Icc (0:ℝ) 1) ∧ 0 ≤ P.weight x

lemma slab_good (ht : 0 ≤ t) (m : ℕ) : (slabTest t ht m).Good := by
  intro x hx
  refine ⟨?_,slab_weight ht m hx⟩
  rw [slab_eval]
  have hn : 0 ≤ 1 - exp (-(t*x)) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hx)))
  have hp := pow_le_one₀ hn (sub_le_self _ (exp_pos _).le) (n := m)
  exact ⟨sub_nonneg.mpr hp,sub_le_self _ (pow_nonneg hn _)⟩

lemma slab_left (ht : 0 ≤ t) (m : ℕ) (hx : 0 ≤ x) :
    1 - (slabTest t ht m).eval x ≤ exp (-((m:ℝ) * exp (-(t*x)))) := by
  rw [slab_eval,sub_sub_cancel,← mul_neg (m:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hx))))
    (one_sub_le_exp_neg _) _

lemma slab_right (ht : 0 ≤ t) (m : ℕ) (hx : 0 ≤ x) :
    (slabTest t ht m).eval x ≤ (m:ℝ) * exp (-(t*x)) := by
  rw [slab_eval]
  have hh := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hx))
  have hs := one_add_mul_le_pow (show -2 ≤ -exp (-(t*x)) by linarith) m
  rw [← sub_eq_add_neg] at hs
  linarith

end Subthree.Frob.Loeb
