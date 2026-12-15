import Subthree.History

/-! From a large row sum to nonvanishing shifts and small atoms.
The scale parameter K.n denotes τ. Here N is the sum of the
two initial forbidden clique sizes, before taking labelled copies. -/
noncomputable section
namespace Subthree
open Overlaps Real Finset Filter
open Overlaps.Cert (Seed Feature factor allowed)

variable {V : Type} [Fintype V] [DecidableEq V] {s : Setting} {P : Plan s}
  {C : Colour V} {W Y Z : Finset V} {a b : Seed V} {N : ℕ}

namespace Scale
variable {K : Scale P}

omit [DecidableEq V] in
lemma row_shift {p r : ℝ} (B : Feature V p r) (τ : ℕ) (x : Seed V) (i : V) :
    B.row τ x i ≤ x.2.val^τ := by
  apply pow_le_pow_left₀ (mul_nonneg x.2.property.1 (le_max_right _ _))
  apply mul_le_of_le_one_right x.2.property.1
  exact max_le (by unfold Weights.excess; linarith [B.mean_le x.1 i,B.hp,x.2.property.1]) zero_le_one

lemma total_le (K : Scale P) (C : Colour V) (Z : Finset V) (a b : Seed V)
    (hy : Y ⊆ W) : K.total C Y Z a b ≤
    W.card * (a.2.val^K.n * b.2.val^K.n) := by
  have hs : ∑ i ∈ W, K.entry C Y Z a b i = K.total C Y Z a b := by
    apply sum_subset (subset_univ W)
    intro i _ hi
    simp [entry,show i ∉ Y from fun h => hi (hy h)]
  rw [← hs,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  unfold entry
  split
  · exact mul_le_mul (row_shift ..) (row_shift ..) (Feature.row_nn ..)
      (pow_nonneg a.2.property.1 _)
  · exact mul_nonneg (pow_nonneg a.2.property.1 _) (pow_nonneg b.2.property.1 _)

omit [Fintype V] [DecidableEq V] in
lemma shift_floor {γ z : ℝ} {τ : ℕ} (hp : 0 < z) (hg : 0 < γ)
    (ht : γ*N/2 ≤ τ) (hw : 0 < (W.card:ℝ)) (hl : log W.card ≤ N)
    (hm : 1 < W.card * z^τ) : exp (-2/γ) ≤ z := by
  have h := Real.log_lt_log one_pos hm
  rw [log_one, log_mul hw.ne' (pow_pos hp _).ne',log_pow] at h
  rw [← Real.log_le_log_iff (exp_pos _) hp, log_exp, div_le_iff₀ hg]
  by_contra! hb
  have h1 : log z < 0 := by
    by_contra! hn
    linarith [mul_nonneg hn hg.le]
  linarith only [h,hl,mul_le_mul_of_nonpos_right ht h1.le,
    mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg N)]

/-- The inputs of (1.2) and the continuation inequalities at a graph state. -/
structure Witness (K : Scale P) (N : ℕ) (c : ℝ) (C : Colour V)
    (W Y Z : Finset V) (a b : Seed V) : Prop where
  bad : C.Bad W N N
  red : Y ⊆ W
  blue : Z ⊆ W
  top : K.Maximal C Y Z a b
  continuation : K.Priced C Y Z a b
  left : c ≤ a.2.val
  right : c ≤ b.2.val
  diffuse : ∀ i, top.μ.mass i ≤ exp (-c*N)

lemma witness_of_large {γ ε : ℝ} (hg : 0 < γ) (hε : 0 < ε)
    (ht : γ*N/2 ≤ K.n) (hb : C.Bad W N N) (hy : Y ⊆ W) (hz : Z ⊆ W)
    (hw : 0 < (W.card:ℝ)) (hl : log W.card ≤ N) (h : K.Maximal C Y Z a b)
    (hp : K.Priced C Y Z a b) (hm : exp (ε*N) < K.total C Y Z a b) :
    K.Witness N (min ε (exp (-2/γ))) C W Y Z a b := by
  have h1 := ((one_le_exp_iff.mpr (mul_nonneg hε.le (Nat.cast_nonneg N))).trans_lt hm).trans_le
    (K.total_le C Z a b hy)
  obtain ⟨ha,hb'⟩ := h.interior (Nat.zero_lt_of_lt K.hn)
  refine ⟨hb,hy,hz,h,hp,le_trans (min_le_right _ _) ?_,le_trans (min_le_right _ _) ?_,?_⟩
  · exact shift_floor ha.1 hg ht hw hl (h1.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (pow_nonneg ha.1.le _) (pow_le_one₀ hb'.1.le hb'.2.le)) hw.le))
  · exact shift_floor hb'.1 hg ht hw hl (h1.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (pow_nonneg hb'.1.le _) (pow_le_one₀ ha.1.le ha.2.le)) hw.le))
  · intro i
    apply le_of_mul_le_mul_right _ h.pos
    rw [h.mass]
    apply (K.entry_le ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hm.le (exp_pos _).le)
    rw [← exp_add,one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_right (min_le_left ε (exp (-2/γ))) (Nat.cast_nonneg N)]

end Scale

/-- Uniform form of the no-sequence condition of §2, specialized to the
histories actually needed in the proof. Losses can be arbitrarily small.
The threshold may depend on every fixed constant. -/
def Plan.Admissible (P : Plan s) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ δ : ℝ, 0 < δ ∧ δ ≤ D ∧
  ∀ γ c : ℝ, 0 < γ → 0 < c → ∀ᶠ N : ℕ in atTop,
    ∀ (K : Scale P), K.n = ⌊γ*(N:ℝ)⌋₊ → K.δ = δ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Colour V) (W Y Z : Finset V)
        (a b : Seed V), ¬ K.Witness N c C W Y Z a b

end Subthree
