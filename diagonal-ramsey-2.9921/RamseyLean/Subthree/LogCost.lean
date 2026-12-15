import Subthree.Entropy

/-! Relate entropy against the original column, its escort and the
uniform law. The same calculation gives the lower bound on the drift
needed for the transpose. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset Tails
variable {V : Type} [Fintype V] {ρ ν ζ : Weights V} {S : Finset V} {u δ ξ : ℝ}

def cost (ν : Weights V) (S : Finset V) (ξ : ℝ) :=
  log (ν.powerSum (1+ξ)) + ξ*log S.card

lemma acZ (ha : AC ρ ν) (ξ : ℝ) : AC ρ (ν.escort (1+ξ)) := by
  intro i hi
  exact div_pos (rpow_pos_of_pos (ha i hi) _) (ν.powerSum_pos _)

lemma acN (hx : 0 < ξ) : AC (ν.escort (1+ξ)) ν := by
  intro i hi
  exact (ν.nonneg i).lt_of_ne (fun hz => hi.ne' (ac ν hx hz.symm))

lemma compare (ha : AC ρ ν) (hs : 0 < (S.card:ℝ)) (ξ : ℝ) :
    KL ρ (ν.escort (1+ξ)) =
      (1+ξ)*KL ρ ν - ξ*ρ.mean (J ρ S) + cost ν S ξ := by
  unfold KL
  rw [← Weights.mean_scale,← Weights.mean_scale,← Weights.mean_sub,
      ← ρ.mean_const (cost ν S ξ),← Weights.mean_add]
  apply eq_mean
  intro i hi
  have hv := ha i hi
  simp only [Weights.escort,Tails.J,cost,log_div (rpow_pos_of_pos hv _).ne'
    (ν.powerSum_pos _).ne',log_rpow hv,log_mul hs.ne' hi.ne']
  ring

lemma drift_lower (ha : AC ρ ν) (ξ : ℝ) (n : ℕ) :
    (n:ℝ)*(KL ρ ν - KL ρ (ν.escort (1+ξ))) ≤ ρ.mean (drift ν (ν.escort (1+ξ)) n) := by
  let z := ν.escort (1+ξ)
  rw [KL,KL,← Weights.mean_sub,← Weights.mean_scale]
  apply ρ.mean_except
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have hz : 0 < z.mass i := acZ ha ξ i hi
  have hv := ha i hi
  have hh := log_le_sub_one_of_pos (div_pos hz hv)
  rw [log_div hz.ne' hv.ne'] at hh
  unfold ratio
  exact (show _ = log (z.mass i) - log (ν.mass i) from sub_sub_sub_cancel_left _ _ _).trans_le hh

variable [DecidableEq V]

lemma to_uniform (h : Control ζ S u δ) (ha : AC ρ ζ) :
    b u δ * ρ.mean (J ρ S) ≤ 1+(1+b u δ)*KL ρ ζ := by
  have eq : ρ.mean (J ζ S) = ρ.mean (J ρ S) - KL ρ ζ := by
    rw [KL,← Weights.mean_sub]
    apply eq_mean
    intro i hi
    have hs := Weights.carried_card h.carried
    rw [Tails.J,Tails.J,log_mul hs.ne' (ha i hi).ne',log_mul hs.ne' hi.ne']
    ring
  have hv := gibbs ha (fun i => b u δ * J ζ S i)
  rw [Weights.mean_scale,eq] at hv
  linarith only [hv,h.hi_moment]

lemma cost_le (h : Control (ν.escort (1+ξ)) S u δ) (hx : 0 < ξ) :
    cost ν S ξ ≤ ξ * (1/b u δ) := by
  let ζ := ν.escort (1+ξ)
  have hu := to_uniform h (same ζ)
  rw [self,mul_zero,add_zero] at hu
  have hc := compare (acN (ν := ν) hx) (Weights.carried_card h.carried) ξ
  rw [self] at hc
  have hv : ζ.mean (J ζ S) ≤ 1/b u δ := (le_div_iff₀' h.bp).mpr hu
  linarith only [hc,mul_le_mul_of_nonneg_left hv hx.le,
    mul_nonneg (by positivity : 0 ≤ 1+ξ) (nonneg (acN (ν := ν) hx))]

omit [DecidableEq V] in
lemma ac_carried (ha : AC ρ ν) (hs : ν.carried S) : ρ.carried S := by
  intro i hi
  exact le_antisymm (not_lt.mp fun hl => (ha i hl).ne' (hs i hi)) (ρ.nonneg _)

def relCost (u δ : ℝ) := (5+2*(1/b u δ))/b u δ
def driftCost (u δ : ℝ) := 2*u*(1+1/b u δ)

lemma bounds (h : Control (ν.escort (1+ξ)) S u δ)
    (hx : 0 < ξ) (he : ξ ≤ 1) {n : ℕ} (hn : (n:ℝ)*ξ ≤ 2*u)
    (ha : AC ρ ν) :
    ρ.mean (J ρ S) ≤ relCost u δ * (1+KL ρ ν) ∧
    -(driftCost u δ * (1+KL ρ ν)) ≤ ρ.mean (drift ν (ν.escort (1+ξ)) n) := by
  let ζ := ν.escort (1+ξ)
  have hb := h.bp
  have hb1 : b u δ ≤ 1 := le_of_mul_le_mul_right (by
    linarith only [h.be,h.small,h.pos]) h.pos
  have hk := nonneg ha
  have ht := acZ ha ξ
  have h1 := compare ha (Weights.carried_card h.carried) ξ
  have h2 : KL ρ ζ ≤ (1+ξ)*KL ρ ν + ξ*(1/b u δ) := by
    linarith only [h1,cost_le h hx,
      mul_nonneg hx.le (uniform_nonneg (ac_carried ht h.carried))]
  have hp : 0 < 1/b u δ := by positivity
  constructor
  · have hu := to_uniform h ht
    have hz : KL ρ ζ ≤ 2*KL ρ ν + 1/b u δ := by
      linarith only [h2,mul_le_mul_of_nonneg_right he hk,mul_le_mul_of_nonneg_right he hp.le]
    unfold relCost
    rw [div_mul_eq_mul_div,le_div_iff₀' hb]
    linarith only [hu,hz,mul_le_mul_of_nonneg_right hb1 (nonneg ht),hk,mul_nonneg hk hp.le]
  · apply le_trans _ (drift_lower ha ξ n)
    have hh := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)
    unfold driftCost
    linarith only [hh,mul_le_mul_of_nonneg_right hn (add_nonneg hk hp.le),
      mul_nonneg h.pos.le (mul_nonneg hk hp.le),h.pos]

end Subthree.Ent

