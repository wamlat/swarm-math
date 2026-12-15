import Subthree.JointSound

/-! Single-column alternatives. In the tangent case the parameter c
is minus the first contact point. -/
namespace Subthree.Numeric
open Real Poisson Ramsey

open Marginal Poisson Compare

inductive Choice where
  | line (s c : Q)
  | sharp (n : ℕ)

def singleRow (i : ℕ) := solo.getD i ⟨660,35,99719903,68954349838773⟩

namespace Choice

def t : Choice → Q
  | .line s _ => s
  | .sharp i => scaled (singleRow i).i 1000

def base : Choice → Q
  | .line _ c => c
  | .sharp _ => 0

noncomputable def factor (f : Choice) := exp (-f.base.v)

def weight : Choice → Q
  | .line s c => ((s*c).ehi*(1-s).decay) / s
  | .sharp i => shift (singleRow i).k 1000

noncomputable def exactWeight : Choice → ℝ
  | .line s c => exp (s.v*c.v - (1-s.v)-log s.v)
  | .sharp i => exp (singleRow i).z

def check (μ K total : Q) : Choice → Bool
  | .line _ c => total.lt (1+c)
  | .sharp i =>
    decide (i < solo.length) && total.le (scaled (singleRow i).value 100000000) &&
      (num 2*μ*K).le ((sharp i).t*(sharp i).t)

lemma weight_ok (f : Choice) (ht : 0 < f.t.v) (hu : f.t.v < 1) :
    0 < f.exactWeight ∧ f.exactWeight ≤ f.weight.v := by
  cases f with
  | line s c =>
    change 0 < s.v at ht
    change s.v < 1 at hu
    refine ⟨exp_pos _,?_⟩
    rw [exactWeight,exp_sub,exp_log ht,weight,Q.div]
    have he := mul_le_mul (s*c).ehi_ok (1-s).decay_ok (exp_pos _).le (Q.nn _)
    rw [Q.mul,Q.complement hu.le,← exp_add,← sub_eq_add_neg] at he
    rw [Q.mul]
    exact div_le_div_of_nonneg_right he ht.le
  | sharp i =>
    refine ⟨exp_pos _,?_⟩
    simpa [exactWeight,weight,SoloRow.z] using shift_ok (singleRow i).k 1000

lemma tangent {s c total : Q} {b : Budget} (ht : 0 < s.v)
    (hb : b.s = s.v) (hu : b.u = 1) (hv : b.v = (line s c).factor * (line s c).exactWeight)
    (he : b.P+b.Q = (line s c).factor*total.v) (hp : total.lt (1+c) = true) : Tangent b := by
  let y := 1/s.v-1-c.v
  have hs : s.v*y = 1-s.v-s.v*c.v := by
    unfold y
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ ht.ne']
    ring
  refine ⟨-c.v,y,hu,?_,hb.symm ▸ ht,?_,?_⟩
  · rw [hb,hv,exactWeight,factor,base,← exp_add,hs]
    congr 1
    ring
  · rw [hb]
    linarith only [hs]
  · rw [he,factor,base,sub_neg_eq_add]
    exact mul_lt_mul_of_pos_left (by simpa using Q.lt_iff.mp hp) (exp_pos _)

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {a : Model Ω M} {j : Bool} {W : ℝ}

lemma finish {x : Site} {F : Cost} {d : ℝ} {K total : Q} {b : Budget} (f : Choice)
    (h : f.check x.μ K total = true) (hs : Scales F) (hx : Within a true x)
    (hd : x.p.v ≤ d) (hd' : d ≤ 1) (hk : a.K true = F d)
    (hr : Request F x.p f.t K)
    (ht : 0 < f.t.v) (ht' : f.t.v < 1)
    (hb : b.s = f.t.v) (hu : b.u = 1) (hv : b.v = f.factor*f.exactWeight)
    (he : b.P+b.Q = f.factor*total.v) :
    Tangent b ∨ (Fee a true 1 ∧ ∃ r ∈ solo, r.Matches b) := by
  cases f with
  | line s c => exact Or.inl (tangent ht hb hu hv he h)
  | sharp i =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hi,hv'⟩,hf⟩ := h
    simp only [factor,base,Q.zero,neg_zero,exp_zero,one_mul] at hv he
    refine Or.inr ⟨hr.fee hs hx hd hd' hk ht ht' ?_,singleRow i,get_mem _ hi,
      he.trans_le ?_,?_,hu,hv⟩
    · have hh := Q.le_iff.mp hf
      simp only [Q.mul,Q.num_v,Nat.cast_ofNat] at hh
      rw [one_mul,sq]
      exact hh
    · simpa [scaled_eq,SoloRow.bound] using Q.le_iff.mp hv'
    · simpa [t,scaled_eq,SoloRow.s] using hb

end Choice
end Subthree.Numeric
