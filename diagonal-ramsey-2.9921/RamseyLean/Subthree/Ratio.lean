import Subthree.Moment

/-! Normalize the column density ratio and bound its rescaled second
moment uniformly once the power exceeds a fixed threshold. -/
noncomputable section
namespace Subthree.Tails
open Overlaps Real Finset
variable {V : Type} [Fintype V] {ζ ν : Weights V} {S : Finset V}
  {u δ a ξ : ℝ}

def ratio (ν ζ : Weights V) (y : V) := ζ.mass y / ν.mass y
def drift (ν ζ : Weights V) (n : ℕ) (i : V) := (n:ℝ)*(ratio ν ζ i-1)

lemma ac (ν : Weights V) (hx : 0 < ξ) {i : V} (h : ν.mass i = 0) :
    (ν.escort (1+ξ)).mass i = 0 := by
  simp [Weights.escort,h,Real.zero_rpow (by positivity : 1+ξ ≠ 0)]

lemma ratio_mul (ν : Weights V) (hx : 0 < ξ) (i : V) :
    ν.mass i * ratio ν (ν.escort (1+ξ)) i = (ν.escort (1+ξ)).mass i := by
  rcases (ν.nonneg i).eq_or_lt with hi|hi
  · rw [← hi,zero_mul,ac ν hx hi.symm]
  exact mul_div_cancel₀ _ hi.ne'

lemma ratio_norm (ν : Weights V) (hx : 0 < ξ) (n : ℕ) :
    ν.mean (fun i => (drift ν (ν.escort (1+ξ)) n i)^2) =
    (n:ℝ)^2 * ((ν.escort (1+ξ)).mean (ratio ν (ν.escort (1+ξ))) - 1) := by
  let z := ν.escort (1+ξ)
  have h : ν.mean (fun i => (ratio ν z i-1)^2) = z.mean (ratio ν z)-1 := by
    have e (i : V) : ν.mass i * (ratio ν z i - 1)^2 =
        z.mass i * ratio ν z i - 2*z.mass i + ν.mass i := by
      have hm : ν.mass i*ratio ν z i = z.mass i := ratio_mul ν hx i
      linarith only [hm,congrArg (fun x => x*ratio ν z i) hm]
    simp only [Weights.mean,e,sum_add_distrib,sum_sub_distrib,← mul_sum,ν.total,z.total]
    ring
  simp only [drift,mul_pow,Weights.mean_scale]
  rw [h]

lemma log_ratio (ν : Weights V) (hs : 0 < (S.card:ℝ)) (_hx : 0 < ξ)
    (he : a*(1+ξ) = ξ) (i : V) (hi : 0 < ν.mass i) :
    ratio ν (ν.escort (1+ξ)) i =
      exp (a*J (ν.escort (1+ξ)) S i) *
      exp ((a-1)*log (ν.powerSum (1+ξ))-a*log S.card) := by
  have hp := ν.powerSum_pos (1+ξ)
  have hz : 0 < (ν.escort (1+ξ)).mass i := div_pos (rpow_pos_of_pos hi _) hp
  rw [← exp_add]
  conv_lhs => rw [← Real.exp_log (show 0 < ratio ν (ν.escort (1+ξ)) i from div_pos hz hi)]
  apply congrArg Real.exp
  unfold ratio J
  rw [Real.log_div hz.ne' hi.ne',Real.log_mul hs.ne' hz.ne']
  unfold Weights.escort
  dsimp only
  rw [Real.log_div (rpow_pos_of_pos hi _).ne' hp.ne',Real.log_rpow hi]
  linarith only [congrArg (fun t => t*log (ν.mass i)) he]

lemma normalized (ν : Weights V) (hs : 0 < (S.card:ℝ)) (hx : 0 < ξ)
    (he : a*(1+ξ) = ξ) :
    (ν.escort (1+ξ)).mean (ratio ν (ν.escort (1+ξ))) =
      (ν.escort (1+ξ)).mean (fun i => exp (a*J (ν.escort (1+ξ)) S i)) *
      (ν.escort (1+ξ)).mean (fun i => exp (-a*J (ν.escort (1+ξ)) S i)) := by
  let z := ν.escort (1+ξ)
  let C := exp ((a-1)*log (ν.powerSum (1+ξ))-a*log S.card)
  have hneg : z.mean (fun i => exp (-a*J z S i)) = C := by
    calc
      _ = ∑ i, ν.mass i * C := by
        apply sum_congr rfl
        intro i _
        rcases (ν.nonneg i).eq_or_lt with hi|hi
        · have hz : z.mass i = 0 := ac ν hx hi.symm
          rw [hz,← hi,zero_mul,zero_mul]
        · have e : ν.mass i * (exp (a*J z S i) * C) = z.mass i := by
            rw [show exp (a*J z S i) * C = _ from (log_ratio ν hs hx he i hi).symm]
            exact ratio_mul ν hx i
          dsimp only
          rw [← e,neg_mul,exp_neg]
          field_simp
      _ = C := by rw [← sum_mul,ν.total,one_mul]
  rw [hneg,← Weights.mean_right]
  apply sum_congr rfl
  intro i _
  rcases (ν.nonneg i).eq_or_lt with hi|hi
  · simp only [ac ν hx hi.symm,zero_mul]
  · rw [log_ratio ν hs hx he i hi]

variable [DecidableEq V]
lemma rescaled (hx : 0 < ξ) (h : Control (ν.escort (1+ξ)) S u δ) {n : ℕ}
    (hn : 0 < n) (he : (u/n)*(1+ξ) = ξ) (hl : 2*(u/n) ≤ b u δ) :
    ν.mean (fun i => (drift ν (ν.escort (1+ξ)) n i)^2) ≤ 1088*(u/b u δ)^2 := by
  have hs := Weights.carried_card h.carried
  rw [ratio_norm ν hx, normalized ν hs hx he]
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hm := moment_product (div_nonneg h.pos.le hp.le) h.bp hl _ h.hi_moment h.lo_moment
  apply (mul_le_mul_of_nonneg_left (sub_le_sub_right hm 1) (sq_nonneg (n:ℝ))).trans
  have hb := h.bp
  apply le_of_eq
  field_simp
  ring

end Subthree.Tails
