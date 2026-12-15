import Subthree.LoebExpMultiply

/-! A finite test for a single slab has both bounded values and nonnegative rate insertions. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
variable {a b x y t : ℝ} {m n : ℕ}
variable (P Q : ExpSum)

def ExpSum.power (P : ExpSum) : ℕ → ExpSum
  | 0 => ExpSum.single 0 le_rfl
  | n + 1 => (P.power n).times P

lemma ExpSum.power_eval (n : ℕ) (x : ℝ) : (P.power n).eval x = P.eval x ^ n := by
  induction n with
  | zero => simp [power,single_eval]
  | succ n ih => rw [power,times_eval,ih,pow_succ]

lemma ExpSum.power_nonpos (hp : 0 ≤ P.eval x) (hw : P.weight x ≤ 0) (n : ℕ) :
    (P.power n).weight x ≤ 0 := by
  induction n with
  | zero => simp [power,single_weight]
  | succ n ih =>
    rw [power,times_weight,power_eval]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg ih hp)
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hp _) hw)

def slabTest (t : ℝ) (ht : 0 ≤ t) (m : ℕ) :=
  ((ExpSum.single t ht).compl.power m).compl

lemma slab_eval (ht : 0 ≤ t) (m : ℕ) (x : ℝ) :
    (slabTest t ht m).eval x = 1 - (1 - exp (-(t*x))) ^ m := by
  rw [slabTest,ExpSum.compl_eval,ExpSum.power_eval,ExpSum.compl_eval,ExpSum.single_eval]

lemma slab_weight (ht : 0 ≤ t) (m : ℕ) (hx : 0 ≤ x) :
    0 ≤ (slabTest t ht m).weight x := by
  rw [slabTest,ExpSum.compl_weight,neg_nonneg]
  apply ExpSum.power_nonpos
  · rw [ExpSum.compl_eval,ExpSum.single_eval,sub_nonneg,exp_le_one_iff,neg_nonpos]
    exact mul_nonneg ht hx
  · rw [ExpSum.compl_weight,ExpSum.single_weight,neg_nonpos]
    exact mul_nonneg ht (exp_pos _).le

end Subthree.Frob.Loeb
