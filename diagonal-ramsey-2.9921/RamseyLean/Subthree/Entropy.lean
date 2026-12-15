import Subthree.Uniform

/-! Relative entropy and the two elementary directions of the finite
Gibbs inequality. Zero weights have no contribution. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset
variable {V : Type} [Fintype V] {ρ ν : Weights V}

def AC (ρ ν : Weights V) := ∀ i, 0 < ρ.mass i → 0 < ν.mass i

def KL (ρ ν : Weights V) := ρ.mean (fun i => log (ρ.mass i) - log (ν.mass i))

lemma same (ν : Weights V) : AC ν ν := fun _ hi => hi

lemma eq_mean (ρ : Weights V) {f g : V → ℝ}
    (h : ∀ i, 0 < ρ.mass i → f i = g i) : ρ.mean f = ρ.mean g :=
  le_antisymm (ρ.mean_except (fun i hi => (h i hi).le)) (ρ.mean_except (fun i hi => (h i hi).ge))

lemma gibbs (h : AC ρ ν) (f : V → ℝ) :
    ρ.mean f ≤ KL ρ ν + ν.mean (fun i => exp (f i)) - 1 := by
  have hi (i : V) : ρ.mass i * f i - ρ.mass i * (log (ρ.mass i) - log (ν.mass i)) ≤
      ν.mass i * exp (f i) - ρ.mass i := by
    rcases (ρ.nonneg i).eq_or_lt with he|he
    · simp [← he,show 0 ≤ ν.mass i * exp (f i) from mul_nonneg (ν.nonneg i) (exp_pos _).le]
    have hn := h i he
    have hh := Bounds.cross_term he.le (mul_pos hn (exp_pos (f i)))
    rw [Real.log_mul hn.ne' (exp_pos _).ne', log_exp] at hh
    linarith only [hh]
  have hh := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_sub_distrib,sum_sub_distrib,ρ.total] at hh
  unfold KL Weights.mean
  linarith only [hh]

lemma nonneg (h : AC ρ ν) : 0 ≤ KL ρ ν := by
  have he := gibbs h (fun _ => 0)
  simp only [Real.exp_zero,Weights.mean_const] at he
  linarith only [he]

lemma self (ρ : Weights V) : KL ρ ρ = 0 := by simp [KL,Weights.mean_const]

lemma dual (ν : Weights V) (f : V → ℝ) {c : ℝ}
    (h : ∀ ρ : Weights V, AC ρ ν → ρ.mean f ≤ KL ρ ν + c) :
    ν.mean (fun i => exp (f i)) ≤ exp c := by
  let z := ν.mean (fun i => exp (f i))
  have hz : 0 < z := by
    obtain ⟨i,hi⟩ : ∃ i, 0 < ν.mass i := by
      by_contra! hh
      have ht := sum_nonpos (s := univ) fun i _ => hh i
      rw [ν.total] at ht
      norm_num at ht
    exact sum_pos' (fun j _ => mul_nonneg (ν.nonneg j) (exp_pos _).le)
      ⟨i,mem_univ _,mul_pos hi (exp_pos _)⟩
  let ρ : Weights V := ⟨fun i => ν.mass i * exp (f i) / z,
    fun i => div_nonneg (mul_nonneg (ν.nonneg i) (exp_pos _).le) hz.le, by
      rw [← sum_div]; exact div_self hz.ne'⟩
  have ha : AC ρ ν := by
    intro i hi
    exact lt_of_le_of_ne (ν.nonneg i) (by intro e; simp [ρ,← e] at hi)
  have he : KL ρ ν = ρ.mean f - log z := by
    rw [KL,← ρ.mean_const (log z),← Weights.mean_sub]
    apply eq_mean
    intro i hi
    have hv := ha i hi
    change log (ν.mass i * exp (f i) / z) - log (ν.mass i) = _
    rw [Real.log_div (mul_pos hv (exp_pos _)).ne' hz.ne',
      Real.log_mul hv.ne' (exp_pos _).ne',log_exp]
    ring
  rw [← Real.log_le_log_iff hz (exp_pos _),log_exp]
  linarith only [he,h ρ ha]

lemma uniform_nonneg {S : Finset V} (h : ρ.carried S) :
    0 ≤ ρ.mean (Tails.J ρ S) := by
  classical
  have hs := Weights.carried_card h
  let ν : Weights V := ⟨fun i => if i ∈ S then (S.card:ℝ)⁻¹ else 0, by
      intro i; split <;> positivity, by
      rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_inv_cancel₀ hs.ne']⟩
  have mem (i : V) (hi : 0 < ρ.mass i) : i ∈ S := by
    by_contra hh; exact hi.ne' (h i hh)
  have ha : AC ρ ν := by
    intro i hi
    simpa [ν,mem i hi] using inv_pos.mpr hs
  apply (nonneg ha).trans_eq
  apply eq_mean
  intro i hi
  simp only [ν,mem i hi,ite_true,Real.log_inv,Tails.J,Real.log_mul hs.ne' hi.ne']
  ring

end Subthree.Ent

