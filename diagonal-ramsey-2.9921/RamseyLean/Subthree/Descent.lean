import Subthree.Exposure

/-! The weighted induction prices arbitrary walks. Both carrier sets may
change before the next optimization. Adapted from Overlaps.Induction. -/
noncomputable section
namespace Subthree
open Overlaps Real Finset
open Overlaps.Cert (Seed allowed)
variable {V : Type} [Fintype V] [DecidableEq V] {s : Setting}
  {P : Plan s} {K : Scale P} {C : Colour V} {k l : ℕ} {M : ℝ}
  {W Y Z : Finset V}

/-- The two support-line bounds available from smaller Ramsey instances. -/
structure Control (P : Plan s) (C : Colour V) (W : Finset V) (k l : ℕ) (M : ℝ) : Prop where
  left : ∀ i ≤ k, ∀ Y ⊆ W, C.Bad Y i l → Y.Nonempty →
    log Y.card ≤ M + P.a*i + P.b*l
  right : ∀ j ≤ l, ∀ Z ⊆ W, C.Bad Z k j → Z.Nonempty →
    s.u * log Z.card ≤ s.u*M + P.e*k + P.c*j

def allowance (P : Plan s) (M : ℝ) (k l i j : ℕ) :=
  (M + P.a*i + P.b*l + (s.u*M + P.e*k + P.c*j))/s.w

namespace Scale

omit [DecidableEq V] in
lemma cost_bound {ν : Weights V} {r ξ u c : ℝ} (hr : 0 ≤ r) (hx : 0 < ξ)
    (hw : 0 < s.w) (he : r * ξ = u / s.w) (h : 0 < r → ν.carried Y)
    (hb : u * log Y.card ≤ c) :
    -ν.penaltyLog r ξ ≤ c/s.w := by
  apply le_trans _ (div_le_div_of_nonneg_right hb hw.le)
  rw [← div_mul_eq_mul_div,← he]
  rcases hr.eq_or_lt with ha|ha
  · simp [← ha,Weights.penaltyLog]
  linarith only [Weights.penalty_support (h ha) hx hr]

omit [DecidableEq V] in
lemma loss_nn (K : Scale P) (a b : Seed V) : 0 ≤ K.loss (support a) (support b) := by
  have hn (x : Seed V) : 1 ≤ ((support x).card:ℝ) := by
    have h : 0 < (support x).card := by exact_mod_cast Weights.carried_card (carried x)
    exact_mod_cast h
  exact add_nonneg (mul_nonneg K.hd.le (Real.log_nonneg (hn a)))
    (mul_nonneg K.dn (Real.log_nonneg (hn b)))

def Small (K : Scale P) (C : Colour V) (W : Finset V) (D : ℝ) :=
  ∀ Y ⊆ W, ∀ Z ⊆ W, ∀ a b, K.Maximal C Y Z a b →
    K.Priced C Y Z a b → K.total C Y Z a b ≤ exp D

set_option maxHeartbeats 1200000 in
theorem upper {D : ℝ} (hs : K.Small C W D) (hc : Control P C W k l M)
    {i j : ℕ} (hi : i ≤ k) (hj : j ≤ l) (hy : Y ⊆ W) (hz : Z ⊆ W)
    (hy' : C.Bad Y i l) (hz' : C.Bad Z k j)
    {a b : Seed V} (ha : allowed Y K.r a) (hb : allowed Z K.b b) :
    K.obj C Y Z a b ≤ exp D * exp (allowance P M k l i j) := by
  induction hn : i+j using Nat.strong_induction_on generalizing i j Y Z a b with
  | h n ih =>
    by_contra! hbig
    obtain ⟨a',b',h,ht⟩ := K.obtain_max C Y Z a b ha hb
      ((mul_pos (exp_pos _) (exp_pos _)).trans hbig)
    have hlim := hbig.trans_le ht
    have hp : K.Priced C Y Z a' b' := by
      intro Y₁ Z₁ r t path a₁ b₁ h₁ h₂
      obtain ⟨hr,ht',hu,hv⟩ := path.remaining hy' hz'
      by_cases e : r+t = 0
      · have er : r = 0 := by omega
        have et : t = 0 := by omega
        simp only [er,et,Nat.cast_zero,mul_zero,add_zero,neg_zero,zero_div,exp_zero,mul_one]
        subst r t
        cases path
        exact h.top _ _ h₁ h₂
      have hi' : i-r ≤ k := by omega
      have hj' : j-t ≤ l := by omega
      have hu' := ih (i-r+(j-t)) (by omega) hi' hj'
        (path.shrink.1.trans hy) (path.shrink.2.trans hz) hu hv h₁ h₂ rfl
      apply hu'.trans
      apply le_trans _ (mul_le_mul_of_nonneg_right hlim.le (exp_pos _).le)
      simp only [← exp_add]
      apply le_of_eq
      unfold allowance
      rw [Nat.cast_sub hr.le,Nat.cast_sub ht'.le]
      congr 1
      ring
    have hsmall := hs Y hy Z hz a' b' h hp
    have hlive : ∃ v, 0 < K.entry C Y Z a' b' v := by
      by_contra! he
      exact (not_le.mpr h.pos) (sum_nonpos fun v _ => he v)
    obtain ⟨v,hv⟩ := hlive
    obtain ⟨hvY,hvZ⟩ := (K.entry_pos _ _ _ _ _ v hv).1
    have hA := cost_bound K.rp.le K.xp s.hw K.rx h.left
      (by simpa using hc.left i hi Y hy hy' ⟨v,hvY⟩ :
        1 * log Y.card ≤ M + P.a*i + P.b*l)
    have hB := cost_bound K.bn K.yp s.hw K.by_eq h.right
      (hc.right j hj Z hz hz' ⟨v,hvZ⟩)
    have he : -K.pen a' b' ≤ allowance P M k l i j := by
      unfold pen normCost allowance
      rw [add_div]
      linarith only [hA,hB,K.loss_nn a' b']
    exact (not_le.mpr hlim) (mul_le_mul hsmall (exp_le_exp.mpr he) (exp_pos _).le
      (exp_pos _).le)

end Scale
end Subthree
