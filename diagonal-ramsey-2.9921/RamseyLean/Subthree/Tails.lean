import Subthree.Support

/-! Uniform exponential tails from the support inequality. A finite
summation by parts gives an exponential moment without infinite sums. -/
noncomputable section
namespace Subthree.Tails
open Overlaps Real Finset
open Variation (massOn)
variable {V : Type} [Fintype V] [DecidableEq V]
variable {ζ : Weights V} {S : Finset V} {u δ : ℝ}

lemma mass (ν : Weights V) (E : Finset V) : massOn ν E = ∑ i ∈ E, ν.mass i := by
  simp [massOn,Weights.mean,Finset.sum_ite_mem]

lemma finite_sum (ν : Weights V) (f : V → ℝ) (S : Finset V)
    (h : ∀ E ⊆ S, ∀ i ∈ E, (∀ j ∈ E, f i ≤ f j) → massOn ν E * (f i)^2 ≤ 1)
    (E : Finset V) (he : E ⊆ S) :
    ∑ i ∈ E, ν.mass i * f i ≤ 2 * √(massOn ν E) := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with e|e
    · simp [e,mass]
    obtain ⟨i,hi,hmin⟩ := E.exists_min_image f e
    let A := massOn ν E
    let B := massOn ν (E.erase i)
    have hm : B + ν.mass i = A := by
      unfold A B
      rw [mass,mass,sum_erase_add _ _ hi]
    have hb : 0 ≤ B := by unfold B; rw [mass];exact sum_nonneg fun j _ => ν.nonneg j
    have ha : B ≤ A := by linarith only [hm,ν.nonneg i]
    have ht : 0 ≤ A := hb.trans ha
    have hh := ih (E.erase i) (erase_ssubset hi) ((erase_subset _ _).trans he)
    rw [← sum_erase_add _ _ hi]
    apply (add_le_add_left hh _).trans
    change 2 * √B + ν.mass i * f i ≤ 2 * √A
    have hf : √A * f i ≤ 1 := by
      have hu : (√A * f i)^2 ≤ 1 := by rw [mul_pow,Real.sq_sqrt ht];exact h E he i hi hmin
      nlinarith [sq_nonneg (√A * f i-1)]
    have hl := Real.sqrt_le_sqrt ha
    have eq : ν.mass i = (√A - √B)*(√A + √B) := by
      rw [mul_comm,← sq_sub_sq,Real.sq_sqrt ht,Real.sq_sqrt hb]
      linarith
    rcases le_total (f i) 0 with hneg|hpos
    · linarith only [hl,mul_nonpos_of_nonneg_of_nonpos (ν.nonneg i) hneg]
    have h₁ : (√A + √B)*f i ≤ 2 := by
      linarith only [mul_le_mul_of_nonneg_right hl hpos,hf]
    rw [eq,mul_assoc (√A-√B)]
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hl)]

structure Control (ζ : Weights V) (S : Finset V) (u δ : ℝ) : Prop where
  pos : 0 < u
  loss : 0 < δ
  small : δ ≤ u
  carried : ζ.carried S
  live : ∀ i ∈ S, 0 < ζ.mass i
  bound : ∀ E : Finset V, 0 < massOn ζ E →
    u*log (massOn ζ E) ≤ δ*(log E.card-log S.card)

def J (ζ : Weights V) (S : Finset V) (i : V) := log (S.card * ζ.mass i)
def b (u δ : ℝ) := δ/(2*u)

namespace Control
variable (h : Control ζ S u δ)
include h
lemma bp : 0 < b u δ := div_pos h.loss (mul_pos (by norm_num) h.pos)
lemma be : 2*b u δ*u = δ := by have hu := h.pos; unfold b; field_simp

lemma sum_one : massOn ζ S = 1 := by
  rw [mass,← ζ.total]
  exact sum_subset (subset_univ _) (fun i _ hi => h.carried i hi)

lemma upper (E : Finset V) (t : ℝ) (ht : ∀ i ∈ E, exp t ≤ S.card*ζ.mass i) :
    massOn ζ E * exp (2*b u δ*t) ≤ 1 := by
  have hS := Weights.carried_card h.carried
  have hE : 0 ≤ massOn ζ E := by rw [mass];exact sum_nonneg fun i _ => ζ.nonneg i
  rcases hE.eq_or_lt with he|he
  · rw [← he,zero_mul]; exact zero_le_one
  have hcard : 0 < (E.card:ℝ) := by
    by_contra! h₀
    have : E = ∅ := card_eq_zero.mp (by exact_mod_cast le_antisymm h₀ (Nat.cast_nonneg _))
    simp [this,mass] at he
  have hh : (E.card:ℝ)*exp t ≤ S.card*massOn ζ E := by
    rw [mass, mul_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum ht
  have l := Real.log_le_log (by positivity) hh
  rw [log_mul hcard.ne' (exp_pos _).ne',log_exp,log_mul hS.ne' he.ne'] at l
  have h1 : massOn ζ E ≤ 1 := by
    rw [mass,← ζ.total]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => ζ.nonneg i)
  have h2 := Real.log_nonpos he.le h1
  rw [← Real.log_le_log_iff (by positivity) one_pos, log_one, log_mul he.ne' (exp_pos _).ne',log_exp]
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [h.bound E he,mul_le_mul_of_nonneg_left l h.loss.le,
    mul_nonpos_of_nonneg_of_nonpos h.loss.le h2, congrArg (fun x => x*t) h.be]


lemma lower (E : Finset V) (he : E ⊆ S) (t : ℝ)
    (ht : ∀ i ∈ E, S.card*ζ.mass i ≤ exp t) : massOn ζ E ≤ exp t := by
  have hs := Weights.carried_card h.carried
  apply le_of_mul_le_mul_left _ hs
  rw [mass,mul_sum]
  apply (sum_le_sum ht).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card he)) (exp_pos _).le

lemma sum_le (f : V → ℝ) (hf : ∀ E ⊆ S, ∀ i ∈ E, (∀ j ∈ E, f i ≤ f j) →
    massOn ζ E * (f i)^2 ≤ 1) : ζ.mean f ≤ 2 := by
  have hs := finite_sum ζ f S hf S Subset.rfl
  rw [h.sum_one,Real.sqrt_one,mul_one] at hs
  apply le_trans _ hs
  apply le_of_eq
  exact (sum_subset (subset_univ _) fun i _ hi => by rw [h.carried i hi,zero_mul]).symm

lemma hi_moment : ζ.mean (fun i => exp (b u δ * J ζ S i)) ≤ 2 := by
  apply h.sum_le
  intro E he i hi hmin
  have hS := Weights.carried_card h.carried
  have hh (j) (hj : j ∈ E) : exp (J ζ S i) ≤ S.card*ζ.mass j := by
    have h' := le_of_mul_le_mul_left (exp_le_exp.mp (hmin j hj)) h.bp
    exact (exp_le_exp.mpr h').trans_eq (exp_log (mul_pos hS (h.live j (he hj))))
  have H := h.upper E _ hh
  rw [← Real.exp_nat_mul]
  push_cast
  rwa [← mul_assoc]

lemma lo_moment : ζ.mean (fun i => exp (-b u δ * J ζ S i)) ≤ 2 := by
  apply h.sum_le
  intro E he i hi hmin
  have hS := Weights.carried_card h.carried
  have hh (j) (hj : j ∈ E) : S.card*ζ.mass j ≤ exp (J ζ S i) := by
    have h' := le_of_mul_le_mul_left
      (by simpa using exp_le_exp.mp (hmin j hj) : b u δ*J ζ S j ≤ b u δ*J ζ S i) h.bp
    exact (exp_log (mul_pos hS (h.live j (he hj)))).symm.trans_le (exp_le_exp.mpr h')
  rw [← Real.exp_nat_mul]
  push_cast
  rcases le_total 0 (J ζ S i) with h0|h0
  · have hn : massOn ζ E ≤ 1 := by
      rw [mass,← ζ.total]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => ζ.nonneg i)
    have hl : 2*(-b u δ * J ζ S i) ≤ 0 := by
      linarith only [mul_nonneg h.bp.le h0]
    exact (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans
      (by rw [one_mul];exact exp_le_one_iff.mpr hl)
  · apply (mul_le_mul_of_nonneg_right (h.lower E he _ hh) (exp_pos _).le).trans
    rw [← exp_add,exp_le_one_iff]
    have h₁ : 2*b u δ ≤ 1 :=
      le_of_mul_le_mul_right (by rw [h.be,one_mul];exact h.small) h.pos
    linarith only [mul_le_mul_of_nonpos_right h₁ h0]

end Control
end Subthree.Tails
