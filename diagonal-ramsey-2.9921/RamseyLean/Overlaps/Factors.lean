module

public import Overlaps.Simplex

/-! The row factor and one-measure variations of a maximizer. -/

@[expose] public section
noncomputable section
namespace Overlaps.Cert
open Real Finset
variable {V : Type} [Fintype V] {p r ξ : ℝ}

abbrev Seed (V : Type) [Fintype V] := Weights V × Set.Icc (0:ℝ) 1

def allowed (Y : Finset V) (r : ℝ) (x : Seed V) := 0 < r → x.1.carried Y

lemma allowed_closed (Y : Finset V) (r : ℝ) : IsClosed {x : Seed V | allowed Y r x} := by
  by_cases hr : 0 < r
  · simp only [allowed,hr,forall_true_left]
    exact (Weights.carried_closed Y).preimage continuous_fst
  · simp [allowed,hr]

def factor (p : ℝ) (H : V → V → ℝ) (n : ℕ) (ν : Weights V) (b : ℝ) (i : V) :=
  (b * max (ν.excess H p b i) 0)^n

structure Feature (V : Type) (p r : ℝ) where
  H : V → V → ℝ
  hp : 0 < p
  pl : p < 1
  rn : 0 ≤ r
  indicator : ∀ i y, H i y = 0 ∨ H i y = 1
  inactive : r = 0 → ∀ i y, H i y = 1

namespace Feature
variable (B : Feature V p r)

def row (n : ℕ) (x : Seed V) := factor p B.H n x.1 x.2.val

lemma row_cont (n : ℕ) (i : V) : Continuous (fun x : Seed V => B.row n x i) := by
  have hm : Continuous (fun x : Seed V => x.1.mean (B.H i)) :=
    (Weights.continuous_mean _).comp continuous_fst
  have hb : Continuous (fun x : Seed V => x.2.val) := continuous_subtype_val.comp continuous_snd
  exact (hb.mul (((hm.sub continuous_const).sub hb).max continuous_const)).pow n

lemma row_nn (n : ℕ) (x : Seed V) (i : V) : 0 ≤ B.row n x i :=
  pow_nonneg (mul_nonneg x.2.property.1 (le_max_right _ _)) n

lemma mean_le (ν : Weights V) (i : V) : ν.mean (B.H i) ≤ 1 := by
  apply Weights.mean_le
  intro y
  rcases B.indicator i y with h|h <;> simp [h]

lemma row_le (n : ℕ) (x : Seed V) (i : V) : B.row n x i ≤ 1 := by
  apply pow_le_one₀ (mul_nonneg x.2.property.1 (le_max_right _ _))
  apply (mul_le_of_le_one_left (le_max_right _ _) x.2.property.2).trans
  exact max_le (by unfold Weights.excess; linarith [B.mean_le x.1 i,B.hp,x.2.property.1]) zero_le_one

lemma row_pos {n : ℕ} (hn : 0 < n) {x : Seed V} {i : V} (h : 0 < B.row n x i) :
    0 < x.2.val ∧ x.2.val < 1 ∧ 0 < x.1.excess B.H p x.2.val i := by
  have hb := x.2.property.1
  have hd : 0 < x.1.excess B.H p x.2.val i := by
    by_contra! e
    unfold row factor at h
    rw [max_eq_right e,mul_zero,zero_pow hn.ne'] at h
    exact lt_irrefl _ h
  refine ⟨?_,?_,hd⟩
  · by_contra! e
    unfold row factor at h
    rw [le_antisymm e hb,zero_mul,zero_pow hn.ne'] at h
    exact lt_irrefl _ h
  · unfold Weights.excess at hd
    linarith [B.mean_le x.1 i,B.hp]

def arm (x : Seed V) (h : 0 < x.2.val ∧ x.2.val < 1) : Arm V p r :=
  ⟨x.1,B.H,x.2.val,h.1,h.2,B.hp,B.pl,B.rn,B.indicator,B.inactive⟩

end Feature

namespace Arm
variable (A : Arm V p r)

def tilted (v : V) (hv : 0 < A.Δ v) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Weights V :=
  A.ν.tilt A.H v θ (A.hp.trans (A.lower hv)) (fun y => (A.bounded v y).1) h0 h1

variable {v : V} (hv : 0 < A.Δ v) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)

lemma tilted_support (y : V) (hy : A.ν.mass y = 0) :
    (A.tilted v hv θ h0 h1).mass y = 0 := by simp [tilted, Weights.tilt, hy]

lemma tilted_one (y : V) (hy : A.H v y = 0) :
    (A.tilted v hv 1 zero_le_one le_rfl).mass y = 0 :=
  A.ν.tilt_support A.H (A.hp.trans (A.lower hv)) (fun y => (A.bounded v y).1) y hy

lemma change_factor {n : ℕ} (hn : 0 < n) {i : V} (hi : 0 < A.Δ i) :
    factor p A.H n (A.tilted v hv θ h0 h1) A.β i =
      factor p A.H n A.ν A.β i * A.gain n θ i v := by
  have he := A.ν.tilt_gain A.H (A.hp.trans (A.lower hv)) (fun y => (A.bounded v y).1)
    h0 h1 i hn A.hp.le A.bp hi
  rw [mul_assoc θ] at he
  unfold factor
  rw [mul_pow, mul_pow, max_eq_left (show 0 ≤ A.ν.excess A.H p A.β i from hi.le),mul_assoc]
  exact congrArg (fun z => A.β^n*z) he

lemma change_cost (ξ : ℝ) :
    (A.tilted v hv θ h0 h1).penaltyLog r ξ - A.ν.penaltyLog r ξ = A.charge ξ θ v := by
  let T := A.ν.density A.H v θ
  have ht : A.ν.mean T = 1 := A.ν.density_mean A.H (A.hp.trans (A.lower hv)) θ
  have ht' : ∀ y, 0 ≤ T y := fun y => add_nonneg (sub_nonneg.mpr h1)
    (mul_nonneg (div_nonneg h0 (A.hp.trans (A.lower hv)).le) (A.bounded v y).1)
  have he := A.ν.escort_ratio (1+ξ) T ht' ht
  have hm : A.tilted v hv θ h0 h1 = A.ν.change T ht' ht := rfl
  rw [hm, Weights.penaltyLog,Weights.penaltyLog,← mul_sub,
    ← Real.log_div (Weights.powerSum_pos _ _).ne' (Weights.powerSum_pos _ _).ne',he]
  exact congrArg (fun z => r * log z)
    (Cost.indicator_moment (A.ν.escort (1+ξ)) (A.H v) (A.indicator v) (A.ν.mean (A.H v)) θ ξ)

include hv in
lemma charge_le (hξ : 0 < ξ) : exp (A.charge ξ 1 v) ≤ unitBound p r ξ := by
  have hm := A.hp.trans (A.lower hv)
  have he := A.change_cost hv zero_le_one le_rfl ξ
  rw [← he, Weights.penaltyLog,Weights.penaltyLog,← mul_sub,
    ← Real.log_div (Weights.powerSum_pos _ _).ne' (Weights.powerSum_pos _ _).ne']
  unfold unitBound
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ A.rn
  apply Real.log_le_log (div_pos (Weights.powerSum_pos _ _) (Weights.powerSum_pos _ _))
  let T := A.ν.density A.H v 1
  have ht : A.ν.mean T = 1 := A.ν.density_mean A.H hm 1
  have ht' : ∀ y, 0 ≤ T y := fun y => add_nonneg (sub_nonneg.mpr le_rfl)
    (mul_nonneg (div_nonneg zero_le_one hm.le) (A.bounded v y).1)
  have ha := A.ν.escort_ratio (1+ξ) T ht' ht
  apply le_trans ha.le
  apply Weights.mean_le
  intro y
  apply Real.rpow_le_rpow (ht' y) _ (by linarith)
  unfold T Weights.density
  rw [sub_self,zero_add]
  exact (mul_le_of_le_one_right (by positivity) (A.bounded v y).2).trans
    (one_div_le_one_div_of_le A.hp (A.lower hv).le)

end Arm
end Overlaps.Cert
