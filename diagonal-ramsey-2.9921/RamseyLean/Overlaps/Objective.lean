module

public import Overlaps.Colour

/-! Maximization at fixed domains. We use the w-th root of the objective. -/

@[expose] public section
noncomputable section
namespace Overlaps.Cert
open Real Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {s : Setting} {P : Plan s} (K : Calibration P) (C : Colour V)

def colourFeature (p r : ℝ) (hp : 0 < p) (hp' : p < 1) (hr : 0 ≤ r)
    (t : Bool) : Feature V p r where
  H i y := if r = 0 then 1 else if C.Adj t i y then 1 else 0
  hp := hp
  pl := hp'
  rn := hr
  indicator := by intro i y; split; simp; split <;> simp
  inactive := by intro he i y; simp [he]

namespace Calibration

def redF : Feature V P.p K.r := colourFeature C _ _ P.hp P.hp' K.rp.le true
def blueF : Feature V P.z K.b := colourFeature C _ _ P.hz P.hz' K.bn false

variable (n : ℕ) (Y Z : Finset V) (a b : Seed V)

def entry (i : V) :=
  if i ∈ Y ∧ i ∈ Z then (K.redF C).row n a i * (K.blueF C).row n b i else 0

def total := ∑ i, K.entry C n Y Z a b i

def pen := a.1.penaltyLog K.r K.ξ + b.1.penaltyLog K.b K.ξ

def obj := K.total C n Y Z a b * exp (-K.pen a b)

lemma entry_nn (i : V) : 0 ≤ K.entry C n Y Z a b i := by
  unfold entry
  split
  · exact mul_nonneg (Feature.row_nn _ _ _ _) (Feature.row_nn _ _ _ _)
  · exact le_rfl

lemma entry_le (i : V) : K.entry C n Y Z a b i ≤ 1 := by
  unfold entry
  split
  · exact (mul_le_of_le_one_left (Feature.row_nn _ _ _ _) (Feature.row_le _ _ _ _)).trans
      (Feature.row_le _ _ _ _)
  · exact zero_le_one

lemma entry_pos (i : V) (hi : 0 < K.entry C n Y Z a b i) :
    (i ∈ Y ∧ i ∈ Z) ∧ 0 < (K.redF C).row n a i ∧ 0 < (K.blueF C).row n b i := by
  unfold entry at hi
  split at hi
  · rename_i h
    exact ⟨h,pos_of_mul_pos_left hi (Feature.row_nn _ _ _ _),
      pos_of_mul_pos_right hi (Feature.row_nn _ _ _ _)⟩
  · exact (lt_irrefl _ hi).elim

lemma total_nn : 0 ≤ K.total C n Y Z a b := sum_nonneg fun i _ => K.entry_nn C n Y Z a b i

lemma obj_cont : Continuous (fun q : Seed V × Seed V => K.obj C n Y Z q.1 q.2) := by
  have ha := Weights.continuous_penalty (V := V) K.r K.ξp
  have hb := Weights.continuous_penalty (V := V) K.b K.ξp
  have ht : Continuous (fun q : Seed V × Seed V => K.total C n Y Z q.1 q.2) := by
    apply continuous_finsetSum
    intro i _
    by_cases hi : i ∈ Y ∧ i ∈ Z
    · simp only [entry,hi]
      exact (((K.redF C).row_cont n i).comp continuous_fst).mul
        (((K.blueF C).row_cont n i).comp continuous_snd)
    · simp [entry,hi,continuous_const]
  exact ht.mul (((ha.comp (continuous_fst.comp continuous_fst)).add
    (hb.comp (continuous_fst.comp continuous_snd))).neg.rexp)

structure Maximal : Prop where
  left : allowed Y K.r a
  right : allowed Z K.b b
  pos : 0 < K.total C n Y Z a b
  top : ∀ a' b', allowed Y K.r a' → allowed Z K.b b' →
    K.obj C n Y Z a' b' ≤ K.obj C n Y Z a b

lemma obtain_max (ha : allowed Y K.r a) (hb : allowed Z K.b b)
    (h : 0 < K.obj C n Y Z a b) :
    ∃ a' b', K.Maximal C n Y Z a' b' ∧ K.obj C n Y Z a b ≤ K.obj C n Y Z a' b' := by
  have hd := (allowed_closed Y K.r).isCompact.prod (allowed_closed Z K.b).isCompact
  obtain ⟨⟨a',b'⟩,⟨ha',hb'⟩,ht⟩ := hd.exists_isMaxOn
    ⟨(a,b),ha,hb⟩ (K.obj_cont C n Y Z).continuousOn
  have hm : K.obj C n Y Z a b ≤ K.obj C n Y Z a' b' := ht (show (a,b) ∈ _ from ⟨ha,hb⟩)
  exact ⟨a',b',⟨ha',hb',pos_of_mul_pos_left (h.trans_le hm) (exp_pos _).le,
    fun a'' b'' h1 h2 => ht (show (a'',b'') ∈ _ from ⟨h1,h2⟩)⟩,hm⟩

lemma remove_penalty {Y' Z' : Finset V} {a' b' : Seed V} {z : ℝ}
    (h : K.obj C n Y' Z' a' b' ≤ K.obj C n Y Z a b * exp (-z)) :
    K.total C n Y' Z' a' b' ≤ K.total C n Y Z a b *
      exp ((a'.1.penaltyLog K.r K.ξ - a.1.penaltyLog K.r K.ξ) +
        (b'.1.penaltyLog K.b K.ξ - b.1.penaltyLog K.b K.ξ) - z) := by
  apply le_of_mul_le_mul_right _ (exp_pos (-K.pen a' b'))
  apply h.trans_eq
  unfold obj
  rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add]
  unfold pen
  congr 2
  ring

namespace Maximal
variable {K C n Y Z a b} (h : K.Maximal C n Y Z a b)

def μ (h : K.Maximal C n Y Z a b) : Weights V where
  mass i := K.entry C n Y Z a b i / K.total C n Y Z a b
  nonneg i := div_nonneg (K.entry_nn C n Y Z a b i) h.pos.le
  total := by rw [← sum_div]; exact div_self h.pos.ne'

lemma mass (i : V) : h.μ.mass i * K.total C n Y Z a b = K.entry C n Y Z a b i :=
  div_mul_cancel₀ _ h.pos.ne'

lemma live {i : V} (hi : 0 < h.μ.mass i) :
    (i ∈ Y ∧ i ∈ Z) ∧ 0 < (K.redF C).row n a i ∧ 0 < (K.blueF C).row n b i :=
  K.entry_pos C n Y Z a b i ((mul_pos hi h.pos).trans_eq (h.mass i))

include h in
lemma interior (hn : 0 < n) :
    (0 < a.2.val ∧ a.2.val < 1) ∧ (0 < b.2.val ∧ b.2.val < 1) := by
  have hex : ∃ i, 0 < h.μ.mass i := by
    by_contra! he
    have hm := sum_nonpos (s := univ) (fun i _ => he i)
    rw [h.μ.total] at hm
    norm_num at hm
  obtain ⟨i,hi⟩ := hex
  obtain ⟨_,ha,hb⟩ := h.live hi
  obtain ⟨h1,h2,_⟩ := (K.redF C).row_pos hn ha
  obtain ⟨h3,h4,_⟩ := (K.blueF C).row_pos hn hb
  exact ⟨⟨h1,h2⟩,h3,h4⟩

def armA (h : K.Maximal C n Y Z a b) (hn : 0 < n) := (K.redF C).arm a (h.interior hn).1
def armB (h : K.Maximal C n Y Z a b) (hn : 0 < n) := (K.blueF C).arm b (h.interior hn).2

include h in
lemma top' (a' b' : Seed V) (h1 : allowed Y K.r a') (h2 : allowed Z K.b b') :
    K.total C n Y Z a' b' ≤ K.total C n Y Z a b * exp
      ((a'.1.penaltyLog K.r K.ξ - a.1.penaltyLog K.r K.ξ) +
        (b'.1.penaltyLog K.b K.ξ - b.1.penaltyLog K.b K.ξ)) := by
  simpa only [sub_zero] using K.remove_penalty C n Y Z a b (a' := a') (b' := b')
    (Y' := Y) (Z' := Z) (z := 0) (by simpa using h.top a' b' h1 h2)

end Maximal
end Calibration
end Overlaps.Cert
