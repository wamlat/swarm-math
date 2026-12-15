import Subthree.TestRows

/-! For any replacement column probability the response has a bounded
positive power, a one-sided pointwise estimate, and a lower mean. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset Tails Variation
open Overlaps.Cert (Arm)
variable {V : Type} [Fintype V] {p r ξ D u δ : ℝ} {n : ℕ} {ρ : Weights V}
  {A : Arm V p r} {μ : Weights V} {c : V → ℝ} {S : Finset V}

def C (u δ : ℝ) := u*(relCost u δ+1)
def B (u δ : ℝ) (ρ ν : Weights V) := C u δ * (1+KL ρ ν)
def F (A : Arm V p r) (n : ℕ) (ρ : Weights V) (i : V) := ρ.mean (Matrix.L A n i)

structure Response (A : Arm V p r) (μ ρ : Weights V) (n : ℕ) (u δ : ℝ) (x : V → ℝ) : Prop where
  active : ∀ i, 0 < μ.mass i → 0 < A.Δ i
  shift : μ.mean A.ratio = 1
  nonneg : ∀ i, 0 < μ.mass i → 0 ≤ x i
  upper : ∀ i, 0 < μ.mass i → A.Δ i * x i ≤ 1
  moment : μ.mean (fun i => (x i)^n) ≤ 1
  error : ∀ i, 0 < μ.mass i →
    A.Δ i * F A n ρ i ≤ A.Δ i * (n * (x i-1)) + B u δ ρ A.ν
  lower : -(driftCost u δ * (1+KL ρ A.ν)) ≤ μ.mean (F A n ρ)

lemma F_mean (st : A.Stationary μ c n ξ D) (hn : 1 < n) (hD : 0 < D)
    (hx : 0 < ξ) (he : r*(1+ξ) = n) (hr : AC ρ A.ν) :
    μ.mean (F A n ρ) = ρ.mean (drift A.ν (A.ν.escort (1+ξ)) n) := by
  unfold F
  rw [μ.mean_comm ρ (Matrix.L A n)]
  apply eq_mean
  intro i hi
  apply mul_left_cancel₀ (hr i hi).ne'
  rw [column_identity st hn hD hx he,drift,mul_left_comm (A.ν.mass i),
    mul_sub (A.ν.mass i),ratio_mul _ hx,mul_one]

variable [DecidableEq V]
lemma build (st : A.Stationary μ c n ξ D) (hn : 1 < n) (hD : 0 < D)
    (hx : 0 < ξ) (he : r*(1+ξ) = n) (h : Control (A.ν.escort (1+ξ)) S u δ)
    (hu : r*ξ = u) (hl : 2*(u/n) ≤ b u δ) (hr : AC ρ A.ν) :
    Response A μ ρ n u δ (X A ρ S (u/n)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have ha : (u/n)*(1+ξ) = ξ := by
    rw [div_mul_eq_mul_div,div_eq_iff hp.ne',← hu,← he]; ring
  have hup := h.pos
  have hhalf : 2*(u/n) ≤ 1 :=
    hl.trans (le_of_mul_le_mul_right (by linarith only [h.be,h.small,hup]) hup)
  have hξ : ξ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hhalf (by positivity : 0 ≤ 1+ξ)
    linarith only [this,ha]
  have hnξ : (n:ℝ)*ξ ≤ 2*u := by
    rw [← he,← hu]
    linarith only [mul_le_mul_of_nonneg_left hξ (mul_nonneg A.rn hx.le)]
  have ht := bounds h hx hξ hnξ hr
  have hs := ac_carried (acZ (same A.ν) ξ) h.carried
  have hv := ac_carried hr hs
  have h0 : 0 ≤ u/n := by positivity
  have h1 : u/n ≤ 1 := by linarith
  have hd := st.active hD hn
  refine ⟨hd,(Scale.Maximal.shift st hD hn).1,fun i hi => (rangeX hv h0 h1 (hd i hi)).1,
    fun i hi => (rangeX hv h0 h1 (hd i hi)).2,power st hn hD hx he hs ha hr,?_,?_⟩
  · intro i hi
    apply (approximation hv h0 h1 (hd i hi) n).trans
    apply add_le_add le_rfl
    rw [mul_div_cancel₀ _ hp.ne',B,C]
    linarith only [mul_le_mul_of_nonneg_left ht.1 hup.le,mul_nonneg hup.le (nonneg hr)]
  · rw [F_mean st hn hD hx he hr]
    exact ht.2

end Subthree.Ent

