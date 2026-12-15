import Subthree.LogCost

/-! Test the original score with a normalized fractional power of an
arbitrary column law. Its ℓʰ norm before normalization equals the norm
of the uniform law. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset
variable {V : Type} [Fintype V] (ρ : Weights V) (S : Finset V) (a : ℝ)

def q (i : V) := ρ.mass i * exp (-a*Tails.J ρ S i)
def z := ∑ i, q ρ S a i

lemma zp : 0 < z ρ S a := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < ρ.mass i := by
    by_contra! hh
    have ht := sum_nonpos (s := univ) fun i _ => hh i
    rw [ρ.total] at ht
    norm_num at ht
  exact sum_pos' (fun j _ => mul_nonneg (ρ.nonneg j) (exp_pos _).le)
    ⟨i,mem_univ _,mul_pos hi (exp_pos _)⟩

def test : Weights V where
  mass i := q ρ S a i / z ρ S a
  nonneg i := div_nonneg (mul_nonneg (ρ.nonneg i) (exp_pos _).le) (zp _ _ _).le
  total := by rw [← sum_div]; exact div_self (zp ρ S a).ne'

lemma average (f : V → ℝ) :
    z ρ S a * (test ρ S a).mean f = ∑ i, q ρ S a i * f i := by
  simp only [Weights.mean,test,mul_sum,← mul_assoc,mul_div_cancel₀ _ (zp ρ S a).ne']

variable {S ρ a} {ξ : ℝ}
lemma test_power (hs : 0 < (S.card:ℝ)) (hx : 0 < ξ) (he : a*(1+ξ) = ξ) :
    (test ρ S a).powerSum (1+ξ) =
      exp (-ξ*log S.card) / (z ρ S a)^(1+ξ) := by
  have hp (i : V) : ((test ρ S a).mass i)^(1+ξ) =
      ρ.mass i * (exp (-ξ*log S.card) / (z ρ S a)^(1+ξ)) := by
    rcases (ρ.nonneg i).eq_or_lt with hi|hi
    · simp [test,q,← hi,zero_rpow (by positivity : 1+ξ ≠ 0)]
    change (ρ.mass i * exp (-a*Tails.J ρ S i) / z ρ S a)^(1+ξ) = _
    rw [Real.div_rpow (by positivity) (zp ρ S a).le, ← mul_div_assoc]
    congr 1
    rw [Real.rpow_def_of_pos (by positivity),log_mul hi.ne' (exp_pos _).ne',log_exp,
      Tails.J,log_mul hs.ne' hi.ne']
    conv_rhs => lhs; rw [← exp_log hi]
    rw [← exp_add]
    congr 1
    linarith only [congrArg (fun t => t*log S.card) he,congrArg (fun t => t*log (ρ.mass i)) he]
  simp only [Weights.powerSum,hp,← sum_mul,ρ.total,one_mul]

lemma deficit (ρ : Weights V) (S : Finset V) {a : ℝ} :
    1-z ρ S a ≤ a*ρ.mean (Tails.J ρ S) := by
  have h := ρ.mean_mono (f := fun i => -a*Tails.J ρ S i+1)
    (g := fun i => exp (-a*Tails.J ρ S i)) (fun i => Real.add_one_le_exp _)
  rw [Weights.mean_add,Weights.mean_scale,Weights.mean_const] at h
  change -a*_+1 ≤ z ρ S a at h
  linarith only [h]

variable [DecidableEq V] (hs : ρ.carried S) (ha : 0 ≤ a) (ha' : a ≤ 1)
include hs ha ha'

lemma majorant (i : V) :
    q ρ S a i ≤ (1-a)*ρ.mass i + a*(if i ∈ S then (S.card:ℝ)⁻¹ else 0) := by
  classical
  by_cases hm : i ∈ S
  · rw [ite_eq_left hm]
    have hv := Weights.carried_card hs
    rcases (ρ.nonneg i).eq_or_lt with hi|hi
    · simp [q,← hi,mul_nonneg ha (inv_nonneg.mpr hv.le)]
    have hc := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-Tails.J ρ S i))
      (sub_nonneg.mpr ha') ha (by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one,mul_neg,
      exp_neg,Tails.J,exp_log (mul_pos hv hi)] at hc
    unfold q Tails.J
    rw [neg_mul,exp_neg]
    apply (mul_le_mul_of_nonneg_left hc hi.le).trans_eq
    field_simp
  · simp [q,hs i hm,hm]

lemma small : z ρ S a ≤ 1 := by
  apply (sum_le_sum (s := univ) fun i _ => majorant hs ha ha' i).trans_eq
  have hv := Weights.carried_card hs
  rw [sum_add_distrib,← mul_sum,← mul_sum,ρ.total,sum_ite_mem,univ_inter,
    sum_const,nsmul_eq_mul,mul_inv_cancel₀ hv.ne']
  ring

lemma error {f : V → ℝ} (hf : ∀ i, f i = 0 ∨ f i = 1) :
    ρ.mean f - z ρ S a * (test ρ S a).mean f ≤ a*(ρ.mean (Tails.J ρ S)+1) := by
  have hh (i : V) : ρ.mass i*f i - q ρ S a i*f i ≤
      ρ.mass i - q ρ S a i + a*(if i ∈ S then (S.card:ℝ)⁻¹ else 0) := by
    rcases hf i with he|he
    · rw [he,mul_zero,mul_zero]
      linarith only [majorant hs ha ha' i,mul_nonneg ha (ρ.nonneg i)]
    · rw [he,mul_one,mul_one]
      apply le_add_of_nonneg_right
      split <;> positivity
  have hv := Weights.carried_card hs
  have hh' := sum_le_sum (s := univ) fun i _ => hh i
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,ρ.total,
    sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_inv_cancel₀ hv.ne'] at hh'
  rw [average,Weights.mean]
  apply hh'.trans
  change 1 - z ρ S a + a*1 ≤ _
  linarith only [deficit ρ S (a := a)]

end Subthree.Ent

