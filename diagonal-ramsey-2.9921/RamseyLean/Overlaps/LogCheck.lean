module

public import Overlaps.Parameters

/-! Integer certificates for logarithms at rational arguments. -/

@[expose] public section
namespace Overlaps.Cert
open Real Finset

def S : ℕ := 1000000000000
noncomputable def val (n : ℕ) := (n:ℝ) / (S:ℝ)

lemma sPos : 0 < (S:ℝ) := by norm_num [S]
lemma val_nonneg (n : ℕ) : 0 ≤ val n := div_nonneg (Nat.cast_nonneg _) sPos.le
lemma val_pos {n : ℕ} (h : 0 < n) : 0 < val n := div_pos (by exact_mod_cast h) sPos
lemma val_lt {a b : ℕ} (h : a < b) : val a < val b :=
  div_lt_div_of_pos_right (by exact_mod_cast h) sPos
lemma val_le {a b : ℕ} (h : a ≤ b) : val a ≤ val b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) sPos.le
lemma val_S : val S = 1 := div_self sPos.ne'
lemma val_zero : val 0 = 0 := by simp [val]
lemma val_lt_one {a : ℕ} (h : a < S) : val a < 1 := (val_lt h).trans_eq val_S
lemma val_sub {a b : ℕ} (h : b ≤ a) : val (a-b) = val a - val b := by
  unfold val
  rw [Nat.cast_sub h, sub_div]

def den : ℕ := 1220496076800 * (8*S)^14
def poly (l : ℕ) : ℕ :=
  1220496076800*(8*S)^14*l^0 +
  1220496076800*(8*S)^13*l^1 +
  610248038400*(8*S)^12*l^2 +
  203416012800*(8*S)^11*l^3 +
  50854003200*(8*S)^10*l^4 +
  10170800640*(8*S)^9*l^5 +
  1695133440*(8*S)^8*l^6 +
  242161920*(8*S)^7*l^7 +
  30270240*(8*S)^6*l^8 +
  3363360*(8*S)^5*l^9 +
  336336*(8*S)^4*l^10 +
  30576*(8*S)^3*l^11 +
  2548*(8*S)^2*l^12 +
  196*(8*S)^1*l^13

def upper (a b l : ℕ) := decide (a * den^8 ≤ b * (poly l)^8)
def lower (a b l : ℕ) :=
  decide (l ≤ 8*S ∧ b * (poly l + 15*l^14)^8 ≤ a * den^8)

lemma den_pos : 0 < (den:ℝ) := by norm_num [den,S]

set_option maxHeartbeats 1500000 in
lemma poly_eq (l : ℕ) : (poly l:ℝ)/den =
    ∑ m ∈ range 14, (val l/8)^m/(m.factorial:ℝ) := by
  norm_num [poly, den, val, S, sum_range_succ, Nat.factorial]
  ring

lemma exp_eight (l : ℕ) : exp (val l) = exp (val l/8)^8 := by
  rw [← exp_nat_mul, show ((8:ℕ):ℝ) * (val l/8) = val l by push_cast; ring]

lemma upper_ok {a b l : ℕ} (ha : 0 < a) (hb : 0 < b) (h : upper a b l = true) :
    log ((a:ℝ)/b) ≤ val l := by
  have hv := val_nonneg l
  have hp := Real.sum_le_exp_of_nonneg (x := val l/8) (by positivity) 14
  rw [← poly_eq] at hp
  have hd := den_pos
  have h' : (a:ℝ) * (den:ℝ)^8 ≤ (b:ℝ) * (poly l:ℝ)^8 := by
    exact_mod_cast (of_decide_eq_true h : a * den^8 ≤ b * (poly l)^8)
  rw [Real.log_le_iff_le_exp (by positivity), exp_eight]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hp 8)
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (b:ℝ)]
  exact h'

lemma lower_ok {a b l : ℕ} (ha : 0 < a) (hb : 0 < b) (h : lower a b l = true) :
    val l ≤ log ((a:ℝ)/b) := by
  unfold lower at h
  obtain ⟨hl,hb'⟩ := of_decide_eq_true h
  have hv := val_nonneg l
  have h8 : val l/8 ≤ 1 := by
    have h' := val_le hl
    norm_num [val,S] at h' ⊢
    linarith
  have hp := Real.exp_bound' (by positivity) h8 (n := 14) (by decide)
  rw [← poly_eq] at hp
  have e : (poly l:ℝ)/den + (val l/8)^14 * (((14:ℕ):ℝ)+1) /
      (((14:ℕ).factorial:ℝ)*((14:ℕ):ℝ)) = ((poly l + 15*l^14:ℕ):ℝ)/den := by
    norm_num [den, val, S, Nat.factorial]
    ring
  rw [e] at hp
  have hd := den_pos
  have h' : (b:ℝ) * ((poly l + 15*l^14:ℕ):ℝ)^8 ≤ (a:ℝ) * (den:ℝ)^8 := by exact_mod_cast hb'
  rw [Real.le_log_iff_exp_le (by positivity), exp_eight]
  apply le_trans (pow_le_pow_left₀ (exp_pos _).le hp 8)
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (b:ℝ)]
  exact h'

lemma common_fee : psi Param.h ≤ val 198154460140 := by
  have hl := lower_ok (a := 25) (b := 7) (l := 1272965675808)
    (by decide) (by decide) (by decide +kernel)
  have hu := upper_ok (a := 25) (b := 7) (l := 1272965675816)
    (by decide) (by decide) (by decide +kernel)
  have hd := lower_ok (a := 1768007883060) (b := S) (l := 569853422945)
    (by decide) (by decide) (by decide +kernel)
  have he : (1-Param.t)*Param.h = log (25/7) := by
    rw [Param.h_def, ← Real.log_inv]
    norm_num [Param.t]
  norm_num [val,S,Param.t] at hl hu hd he
  have hmid : (88400394153:ℝ)/50000000000 ≤ Param.h := by linarith
  have hlog := hd.trans (Real.log_le_log (by norm_num) hmid)
  unfold psi
  norm_num [val,S]
  linarith

end Overlaps.Cert
