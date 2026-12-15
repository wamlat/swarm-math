import Subthree.ExactFraction
import Subthree.Local

/-! Enclosures for the exponential and its centred remainder. The
degree 13 polynomial is shared with the earlier Ramsey proof. -/
namespace Subthree.Numeric
open Real Overlaps.Cert Poisson

lemma denP : 0 < den^8 := pow_pos (show 0 < den by decide) _

def expBelow (l : ℕ) : Q := ⟨(poly l)^8,den^8,denP⟩
def expAbove (l : ℕ) : Q :=
  if l ≤ 8*S then ⟨(poly l + 15*l^14)^8,den^8,denP⟩ else num (3^(l/S+1))

lemma below_sound (l : ℕ) : (expBelow l).v ≤ exp (val l) := by
  have hv := val_nonneg l
  have h := sum_le_exp_of_nonneg (x := val l/8) (by positivity) 14
  rw [← poly_eq] at h
  rw [exp_eight]
  simpa only [expBelow,Q.v,Nat.cast_pow,div_pow] using
    pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) den_pos.le) h 8

lemma above_sound (l : ℕ) : exp (val l) ≤ (expAbove l).v := by
  unfold expAbove
  split
  · rename_i hl
    have hv := val_nonneg l
    have h8 : val l/8 ≤ 1 := by
      have h' := val_le hl
      norm_num [val,S] at h' ⊢
      linarith
    have h := Real.exp_bound' (by positivity) h8 (n := 14) (by decide)
    rw [← poly_eq] at h
    have e : (poly l:ℝ)/den + (val l/8)^14 * (((14:ℕ):ℝ)+1) /
        (((14:ℕ).factorial:ℝ)*((14:ℕ):ℝ)) = ((poly l + 15*l^14:ℕ):ℝ)/den := by
      norm_num [den,val,S,Nat.factorial]
      ring
    rw [e] at h
    rw [exp_eight]
    simpa only [Q.v,Nat.cast_pow,div_pow] using pow_le_pow_left₀ (exp_pos _).le h 8
  · let n := l/S+1
    have ht : val l ≤ (n:ℝ)*1 := by
      rw [mul_one,val,div_le_iff₀ sPos,mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ l (show 0 < S by decide)).le
    apply (exp_le_exp.mpr ht).trans
    rw [exp_nat_mul,Q.num_v,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _

namespace Q

def elo (x : Q) := fix (expBelow x.floor).floor
def ehi (x : Q) := fix (expAbove x.ceil).ceil
def flo (x : Q) := x.elo-(1+x)
def fhi (x : Q) := x.ehi-(1+x)

lemma elo_ok (x : Q) : x.elo.v ≤ exp x.v :=
  (expBelow x.floor).floor_ok.trans ((below_sound _).trans (exp_le_exp.mpr x.floor_ok))

lemma ehi_ok (x : Q) : exp x.v ≤ x.ehi.v :=
  (exp_le_exp.mpr x.ceil_ok).trans ((above_sound _).trans (expAbove x.ceil).ceil_ok)

lemma sub_zero {a b : Q} (h : a.v ≤ b.v) : (a-b).v = 0 := by
  have ht : a.n*b.d ≤ b.n*a.d := of_decide_eq_true (le_iff.mpr h)
  change ((a.n*b.d-b.n*a.d:ℕ):ℝ)/(↑(a.d*b.d:ℕ)) = _
  rw [Nat.sub_eq_zero_of_le ht,Nat.cast_zero,zero_div]

lemma flo_ok (x : Q) : x.flo.v ≤ φ x.v := by
  unfold flo
  rcases le_total (1+x).v x.elo.v with h|h
  · rw [sub h,add,one]
    unfold φ
    linarith only [x.elo_ok]
  · rw [sub_zero h]
    exact φ_nn _

lemma fhi_ok (x : Q) : φ x.v ≤ x.fhi.v := by
  apply le_trans _ (sub_bound x.ehi (1+x))
  rw [add,one]
  unfold φ
  linarith only [x.ehi_ok]

end Q
end Subthree.Numeric
