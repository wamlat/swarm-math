module

public import Overlaps.Growth

/-! Induction on the two remaining clique sizes replaces a global
choice among all partial cliques. -/

@[expose] public section
noncomputable section
namespace Overlaps.Cert
open Real Finset
variable {V : Type} [Fintype V] [DecidableEq V] {s : Setting}
  {P : Plan s} {K : Calibration P} {C : Colour V} {k l : ℕ} {M : ℝ}
  {W Y Z : Finset V}

/-- The two support-line bounds available from smaller Ramsey instances. -/
structure Control (P : Plan s) (C : Colour V) (W : Finset V) (k l : ℕ) (M : ℝ) : Prop where
  left : ∀ i ≤ k, ∀ Y ⊆ W, C.Bad Y i l → Y.Nonempty →
    log Y.card ≤ M + P.a*i + P.b*l
  right : ∀ j ≤ l, ∀ Z ⊆ W, C.Bad Z k j → Z.Nonempty →
    s.u * log Z.card ≤ s.u*M + P.e*k + P.c*j

def allowance (P : Plan s) (M : ℝ) (k l i j : ℕ) :=
  (M + P.a*i + P.b*l + (s.u*M + P.e*k + P.c*j))/s.w

namespace Calibration

omit [DecidableEq V] in
lemma penalty_estimate (K : Calibration P) {u c : ℝ} (hu : 0 ≤ u)
    {ν : Weights V} (h : 0 < u/(K.ξ*s.w) → ν.carried Y)
    (_hY : Y.Nonempty) (hb : u * log Y.card ≤ c) :
    -ν.penaltyLog (u/(K.ξ*s.w)) K.ξ ≤ c/s.w := by
  have hw := s.hw
  have hx := K.ξp
  rcases hu.eq_or_lt with e|e
  · subst u
    simp [Weights.penaltyLog] at hb ⊢
    exact div_nonneg hb hw.le
  have h' : 0 < u/(K.ξ*s.w) := by positivity
  have hpen := Weights.penalty_support (h h') K.ξp h'.le
  rw [show u/(K.ξ*s.w)*K.ξ = u/s.w by field_simp] at hpen
  apply le_trans _ (div_le_div_of_nonneg_right hb hw.le)
  rw [← div_mul_eq_mul_div]
  linarith only [hpen]

namespace Scale
variable (D : Scale K)

def limit (M : ℝ) (k l i j : ℕ) := 1/D.δ * exp (allowance P M k l i j)

lemma limit_pos (M : ℝ) (k l i j : ℕ) : 0 < D.limit M k l i j :=
  mul_pos (one_div_pos.mpr D.hδ) (exp_pos _)

lemma limit_left {i j : ℕ} (hi : 1 ≤ i) :
    D.limit M k l (i-1) j = D.limit M k l i j * exp (-(P.a/s.w)) := by
  unfold limit allowance
  rw [Nat.cast_sub hi,Nat.cast_one,mul_assoc,← exp_add]
  congr 2
  ring

lemma limit_right {i j : ℕ} (hj : 1 ≤ j) :
    D.limit M k l i (j-1) = D.limit M k l i j * exp (-(P.c/s.w)) := by
  unfold limit allowance
  rw [Nat.cast_sub hj,Nat.cast_one,mul_assoc,← exp_add]
  congr 2
  ring

set_option maxHeartbeats 1000000 in
theorem upper (hc : Control P C W k l M) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ l)
    (hy : Y ⊆ W) (hz : Z ⊆ W) (hy' : C.Bad Y i l) (hz' : C.Bad Z k j)
    {a b : Seed V} (ha : allowed Y K.r a) (hb : allowed Z K.b b) :
    K.obj C D.n Y Z a b ≤ D.limit M k l i j := by
  induction hn : i+j using Nat.strong_induction_on generalizing i j Y Z a b with
  | h n ih =>
    by_contra! hbig
    obtain ⟨a',b',h,ht⟩ := K.obtain_max C D.n Y Z a b ha hb ((D.limit_pos _ _ _ _ _).trans hbig)
    have hlim := hbig.trans_le ht
    have hsmall : K.total C D.n Y Z a' b' ≤ 1/D.δ := by
      apply D.small h
      · intro v hv _ a₁ b₁ h₁ h₂
        have hi' := hy'.1.one_lt hv
        have hu := ih (i-1+j) (by omega) (Nat.sub_le i 1 |>.trans hi) hj
          ((C.cut_sub Y true v).trans hy) hz (hy'.red hv) hz' h₁ h₂ rfl
        rw [D.limit_left hi'.le] at hu
        exact hu.trans (mul_le_mul_of_nonneg_right hlim.le (exp_pos _).le)
      · intro v _ hv a₁ b₁ h₁ h₂
        have hj' := hz'.2.one_lt hv
        have hu := ih (i+(j-1)) (by omega) hi (Nat.sub_le j 1 |>.trans hj)
          hy ((C.cut_sub Z false v).trans hz) hy' (hz'.blue hv) h₁ h₂ rfl
        rw [D.limit_right hj'.le] at hu
        exact hu.trans (mul_le_mul_of_nonneg_right hlim.le (exp_pos _).le)
    have hs : ∃ v, 0 < K.entry C D.n Y Z a' b' v := by
      by_contra! he
      exact (not_le.mpr h.pos) (sum_nonpos fun v _ => he v)
    obtain ⟨v,hv⟩ := hs
    obtain ⟨hvY,hvZ⟩ := (K.entry_pos _ _ _ _ _ _ v hv).1
    have hY : Y.Nonempty := ⟨v,hvY⟩
    have hZ : Z.Nonempty := ⟨v,hvZ⟩
    have hA := K.penalty_estimate (u := 1) zero_le_one (ν := a'.1) h.left hY
      (by simpa using hc.left i hi Y hy hy' hY :
        1 * log Y.card ≤ M + P.a*i + P.b*l)
    have hB := K.penalty_estimate s.hu (ν := b'.1) h.right hZ (hc.right j hj Z hz hz' hZ)
    have he : -K.pen a' b' ≤ allowance P M k l i j := by
      unfold pen r Calibration.b allowance
      rw [add_div]
      linarith only [hA,hB]
    exact (not_le.mpr hlim) (mul_le_mul hsmall (exp_le_exp.mpr he) (exp_pos _).le
      (one_div_pos.mpr D.hδ).le)

end Scale
end Calibration
end Overlaps.Cert
