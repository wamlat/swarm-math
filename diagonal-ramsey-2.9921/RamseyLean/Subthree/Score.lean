import Subthree.Profile

/-! The w-th root of (1.1), with support loss measured in these same
units. A zero blue mass gives a dummy column of constant entries. Its
optimized factor is independent of the state and cancels in comparisons. -/
noncomputable section
namespace Subthree
open Overlaps Real Finset
open Overlaps.Cert (Seed Feature allowed allowed_closed colourFeature factor Arm)
variable {V : Type} [Fintype V] [DecidableEq V]
  {s : Setting} {P : Plan s}

structure Scale (P : Plan s) where
  n : ℕ
  δ : ℝ
  hn : 1 < n
  hd : 0 < δ
  hr : 1/s.w < n
  hb : s.u/s.w < n

namespace Scale
variable (K : Scale P)
def r := (K.n : ℝ) - 1/s.w
def b := if s.u = 0 then (0:ℝ) else K.n - s.u/s.w
def x := (1/s.w)/K.r
def y := if s.u = 0 then (1:ℝ) else (s.u/s.w)/K.b
def d := if s.u = 0 then (0:ℝ) else K.δ

lemma rp : 0 < K.r := sub_pos.mpr K.hr
lemma bzero : K.b = 0 ↔ s.u = 0 := by
  unfold b
  split
  · simp_all
  · simp_all [(sub_pos.mpr K.hb).ne']
lemma bn : 0 ≤ K.b := by
  unfold b
  split
  · exact le_rfl
  · exact (sub_pos.mpr K.hb).le
lemma xp : 0 < K.x := div_pos (one_div_pos.mpr s.hw) K.rp
lemma yp : 0 < K.y := by
  unfold y
  split
  · exact one_pos
  · rename_i hu
    exact div_pos (div_pos (lt_of_le_of_ne s.hu (Ne.symm hu)) s.hw)
      (lt_of_le_of_ne K.bn (Ne.symm (mt K.bzero.mp hu)))
lemma rx : K.r*K.x = 1/s.w := mul_div_cancel₀ _ K.rp.ne'
lemma by_eq : K.b*K.y = s.u/s.w := by
  unfold y
  split
  · rename_i hu; rw [K.bzero.mpr hu, hu, zero_mul, zero_div]
  · rename_i hu; exact mul_div_cancel₀ _ (mt K.bzero.mp hu)
lemma dn : 0 ≤ K.d := by unfold d; split <;> [exact le_rfl; exact K.hd.le]
lemma du : K.d ≤ K.δ := by unfold d; split <;> [exact K.hd.le; exact le_rfl]

variable (C : Colour V)

def redF : Feature V P.p K.r := colourFeature C _ _ P.hp P.hp' K.rp.le true
def blueF : Feature V P.z K.b := colourFeature C _ _ P.hz P.hz' K.bn false

variable (Y Z : Finset V) (a b : Seed V)

def entry (i : V) :=
  if i ∈ Y ∧ i ∈ Z then (K.redF C).row K.n a i * (K.blueF C).row K.n b i else 0

def total := ∑ i, K.entry C Y Z a b i

def normCost := a.1.penaltyLog K.r K.x + b.1.penaltyLog K.b K.y

def bare := K.total C Y Z a b * exp (-K.normCost a b)

lemma entry_nn (i : V) : 0 ≤ K.entry C Y Z a b i := by
  unfold entry
  split
  · exact mul_nonneg (Feature.row_nn _ _ _ _) (Feature.row_nn _ _ _ _)
  · exact le_rfl

lemma entry_le (i : V) : K.entry C Y Z a b i ≤ 1 := by
  unfold entry
  split
  · exact (mul_le_of_le_one_left (Feature.row_nn _ _ _ _) (Feature.row_le _ _ _ _)).trans
      (Feature.row_le _ _ _ _)
  · exact zero_le_one

lemma entry_pos (i : V) (hi : 0 < K.entry C Y Z a b i) :
    (i ∈ Y ∧ i ∈ Z) ∧ 0 < (K.redF C).row K.n a i ∧ 0 < (K.blueF C).row K.n b i := by
  unfold entry at hi
  split at hi
  · rename_i h
    exact ⟨h,pos_of_mul_pos_left hi (Feature.row_nn _ _ _ _),
      pos_of_mul_pos_right hi (Feature.row_nn _ _ _ _)⟩
  · exact (lt_irrefl _ hi).elim

lemma total_nn : 0 ≤ K.total C Y Z a b := sum_nonneg fun i _ => K.entry_nn C Y Z a b i

lemma bare_cont : Continuous (fun q : Seed V × Seed V => K.bare C Y Z q.1 q.2) := by
  have ha := Weights.continuous_penalty (V := V) K.r K.xp
  have hb := Weights.continuous_penalty (V := V) K.b K.yp
  have ht : Continuous (fun q : Seed V × Seed V => K.total C Y Z q.1 q.2) := by
    apply continuous_finsetSum
    intro i _
    by_cases hi : i ∈ Y ∧ i ∈ Z
    · simp only [entry,hi]
      exact (((K.redF C).row_cont K.n i).comp continuous_fst).mul
        (((K.blueF C).row_cont K.n i).comp continuous_snd)
    · simp [entry,hi,continuous_const]
  exact ht.mul (((ha.comp (continuous_fst.comp continuous_fst)).add
    (hb.comp (continuous_fst.comp continuous_snd))).neg.rexp)

def support (a : Seed V) := univ.filter fun i => a.1.mass i ≠ 0
def loss (S T : Finset V) := K.δ * log S.card + K.d * log T.card
def pen := K.normCost a b + K.loss (support a) (support b)
def obj := K.total C Y Z a b * exp (-K.pen a b)

omit [DecidableEq V] in
lemma carried (a : Seed V) : a.1.carried (support a) := by
  intro i hi
  by_contra h
  exact hi (mem_filter.mpr ⟨mem_univ _,h⟩)

lemma support_sub {a : Seed V} {S : Finset V} (h : a.1.carried S) : support a ⊆ S := by
  intro i hi
  by_contra hn
  exact (mem_filter.mp hi).2 (h i hn)

lemma loss_le {S T : Finset V} (ha : a.1.carried S) (hb : b.1.carried T) :
    K.loss (support a) (support b) ≤ K.loss S T :=
  add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log (Weights.carried_card (carried a))
    (Nat.cast_le.mpr (card_le_card (support_sub ha)))) K.hd.le)
    (mul_le_mul_of_nonneg_left (Real.log_le_log (Weights.carried_card (carried b))
    (Nat.cast_le.mpr (card_le_card (support_sub hb)))) K.dn)

lemma obj_eq : K.obj C Y Z a b =
    K.bare C Y Z a b * exp (-K.loss (support a) (support b)) := by
  rw [obj, bare, pen, neg_add, exp_add, mul_assoc]

structure Maximal : Prop where
  left : allowed Y K.r a
  right : allowed Z K.b b
  pos : 0 < K.total C Y Z a b
  top : ∀ a' b', allowed Y K.r a' → allowed Z K.b b' →
    K.obj C Y Z a' b' ≤ K.obj C Y Z a b

/-- Optimize on each closed face, then take the best of the finitely many
faces. Passing to a smaller actual support can only improve the value. -/
lemma obtain_max (ha : allowed Y K.r a) (hb : allowed Z K.b b)
    (h : 0 < K.obj C Y Z a b) :
    ∃ a' b', K.Maximal C Y Z a' b' ∧ K.obj C Y Z a b ≤ K.obj C Y Z a' b' := by
  classical
  let D (q : Finset V × Finset V) : Set (Seed V × Seed V) :=
    {u | allowed Y K.r u ∧ u.1.carried q.1} ×ˢ {v | allowed Z K.b v ∧ v.1.carried q.2}
  let pool := univ.filter fun q => (D q).Nonempty
  have key (u v : Seed V) (hu : allowed Y K.r u) (hv : allowed Z K.b v) :
      (support u,support v) ∈ pool :=
    mem_filter.mpr ⟨mem_univ _,⟨(u,v),⟨hu,carried u⟩,hv,carried v⟩⟩
  have best (q) (hq : q ∈ pool) : ∃ z ∈ D q, ∀ w ∈ D q,
      K.bare C Y Z w.1 w.2 ≤ K.bare C Y Z z.1 z.2 := by
    have hc : IsCompact (D q) := ((allowed_closed Y K.r).inter
      ((Weights.carried_closed q.1).preimage continuous_fst)).isCompact.prod
      ((allowed_closed Z K.b).inter ((Weights.carried_closed q.2).preimage continuous_fst)).isCompact
    exact hc.exists_isMaxOn (mem_filter.mp hq).2 (K.bare_cont C Y Z).continuousOn
  choose z hz hm using best
  let val (q : pool) := K.obj C Y Z (z q q.property).1 (z q q.property).2
  let : Nonempty ↥pool := ⟨⟨_,key a b ha hb⟩⟩
  obtain ⟨q,_,hq⟩ := exists_max_image univ val univ_nonempty
  obtain ⟨⟨hl,_⟩,hr,_⟩ := hz q q.property
  have top (u v : Seed V) (hu : allowed Y K.r u) (hv : allowed Z K.b v) :
      K.obj C Y Z u v ≤ val q := by
    let p : pool := ⟨_,key u v hu hv⟩
    apply le_trans _ (hq p (mem_univ _))
    obtain ⟨⟨_,hs⟩,_,ht⟩ := hz p p.property
    unfold val
    rw [obj_eq,obj_eq]
    apply mul_le_mul (hm p p.property (u,v) ⟨⟨hu,carried u⟩,hv,carried v⟩)
      (exp_le_exp.mpr (neg_le_neg (K.loss_le _ _ hs ht))) (exp_pos _).le
    exact mul_nonneg (K.total_nn _ _ _ _ _) (exp_pos _).le
  have ht := top a b ha hb
  exact ⟨_,_,⟨hl,hr,pos_of_mul_pos_left (h.trans_le ht) (exp_pos _).le,top⟩,ht⟩

namespace Maximal
variable {K C Y Z a b} (h : K.Maximal C Y Z a b)

def μ (h : K.Maximal C Y Z a b) : Weights V where
  mass i := K.entry C Y Z a b i / K.total C Y Z a b
  nonneg i := div_nonneg (K.entry_nn C Y Z a b i) h.pos.le
  total := by rw [← sum_div]; exact div_self h.pos.ne'

lemma mass (i : V) : h.μ.mass i * K.total C Y Z a b = K.entry C Y Z a b i :=
  div_mul_cancel₀ _ h.pos.ne'

lemma live {i : V} (hi : 0 < h.μ.mass i) :
    (i ∈ Y ∧ i ∈ Z) ∧ 0 < (K.redF C).row K.n a i ∧ 0 < (K.blueF C).row K.n b i :=
  K.entry_pos C Y Z a b i ((mul_pos hi h.pos).trans_eq (h.mass i))

include h in
lemma interior (hn : 0 < K.n) :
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

def armA (h : K.Maximal C Y Z a b) (hn : 0 < K.n) := (K.redF C).arm a (h.interior hn).1
def armB (h : K.Maximal C Y Z a b) (hn : 0 < K.n) := (K.blueF C).arm b (h.interior hn).2

end Maximal
end Scale
end Subthree
