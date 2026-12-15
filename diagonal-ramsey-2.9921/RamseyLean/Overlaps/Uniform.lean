module

public import Overlaps.Records

/-! Uniform induction for the logarithmic bound. -/

@[expose] public section
noncomputable section
namespace Overlaps.Cert
open Bounds Real Filter Finset

def Safe (T : ℝ) := 401 ≤ T ∧ ∀ i : ℕ, 4 ≤ i → i < 200 →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Colour V) (W : Finset V)
    (k l : ℕ) (g : ℝ), Record C W k l g → Anchor k l i g →
      RangeOK C W i → T < (k:ℝ)+l → T < W.card → False

theorem exists_safe : ∃ T, Safe T := by
  have h := (eventually_all_finite (Set.finite_Ico (4:ℕ) 200)).mpr
    (fun i hi => no_record_at hi.1 hi.2)
  obtain ⟨T,hT,h'⟩ := ((eventually_ge_atTop (401:ℝ)).and h).exists
  exact ⟨T,hT,fun i hi hi' => h' i ⟨hi,hi'⟩⟩

variable {V : Type} [Fintype V] [DecidableEq V] {C : Colour V} {W : Finset V}
  {k l i : ℕ} {g T : ℝ}

omit [Fintype V] in
lemma log_size (h : C.Bad W k l) (hw : W.Nonempty) :
    log W.card ≤ (k:ℝ)+l := by
  have a := Colour.elementary (p := 1/2) (by norm_num) (by norm_num) h
  have hw' : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  have h' := Real.log_le_log (show 0 < (W.card:ℝ) by exact hw')
    ((le_add_of_nonneg_right zero_le_one).trans a)
  rw [log_exp, show (1:ℝ)-1/2 = 1/2 by norm_num, one_div, log_inv] at h'
  have h2 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  linarith only [h',mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg l)]

omit [Fintype V] in
lemma entropy_bound (h : C.Bad W k l) :
    (W.card:ℝ)+1 ≤ exp (((k:ℝ)+l) * binary ((l:ℝ)/((k:ℝ)+l))) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast h.1.pos
  have hl : 0 < (l:ℝ) := by exact_mod_cast h.2.pos
  have hn : 0 < (k:ℝ)+l := by positivity
  let p := (l:ℝ)/((k:ℝ)+l)
  have hp : 0 < p := div_pos hl hn
  have hp' : p < 1 := (div_lt_one hn).mpr (by linarith)
  have e := Colour.elementary (sub_pos.mpr hp') (by linarith : 1-p < 1) h
  rw [sub_sub_cancel] at e
  apply e.trans_eq
  have he : ((k:ℝ)+l)*p = l := mul_div_cancel₀ _ hn.ne'
  have hf : ((k:ℝ)+l)*(1-p) = k := by linarith
  change _ = exp (((k:ℝ)+l)*binary p)
  congr 1
  unfold binary
  linarith only [congrArg (fun x => x*log p) he,congrArg (fun x => x*log (1-p)) hf]

omit [Fintype V] in
lemma first_bound (h : C.Bad W k l) (hw : W.Nonempty) (hlo : 100*l ≤ k+l) :
    log W.card < firstLine k l := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast h.1.pos
  have hn : 0 < (k:ℝ)+l := by positivity
  have hw' : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  have he := Real.log_le_log hw'
    ((le_add_of_nonneg_right zero_le_one).trans (entropy_bound h))
  rw [log_exp] at he
  have hs : 100*(l:ℝ) ≤ (k:ℝ)+l := by exact_mod_cast hlo
  have ht : (l:ℝ)/((k:ℝ)+l) ≤ 1/100 := (div_le_iff₀ hn).mpr (by linarith)
  apply he.trans_lt
  apply (mul_lt_mul_of_pos_left (first_segment (by positivity) ht) hn).trans_eq
  rw [firstLine,F_zero,F_knot (by decide : 4 ≤ 4) (by decide)]
  unfold mix
  field_simp
  ring

def Earlier (V : Type) [Fintype V] [DecidableEq V] (T : ℝ) (n : ℕ) :=
  ∀ j m : ℕ, j+m < n → ∀ (C : Colour V) (Y : Finset V), C.Bad Y j m →
  Y.Nonempty → ∀ b, Track j m b ∨ Track m j b → log Y.card ≤ T+b

lemma make_record (h : C.Bad W k l) (hw : W.Nonempty) (hg : Track k l g)
    (ht : 0 ≤ T) (he : Earlier V T (k+l)) (hb : T+g < log W.card) : Record C W k l g := by
  refine ⟨hw,by linarith,h,?_⟩
  intro j hj m hm Y hy hbad hn u a b hu hs
  rcases lt_or_eq_of_le (Nat.add_le_add hj hm) with hsmall|heq
  · have hx : ∃ d, (Track j m d ∨ Track m j d) ∧ u*d ≤ a*j + b*m := by
      rcases le_total m j with h'|h'
      · obtain ⟨d,hd⟩ := track_exists h'
        exact ⟨d,.inl hd,by linarith only [hd.support hs.swap]⟩
      · obtain ⟨d,hd⟩ := track_exists h'
        exact ⟨d,.inr hd,hd.support hs⟩
    obtain ⟨d,hd,hd'⟩ := hx
    have hlog := he _ _ hsmall C Y hbad hn d hd
    have h' : log Y.card ≤ log W.card - g + d := by linarith only [hlog,hb]
    linarith only [hd',mul_le_mul_of_nonneg_left h' hu]
  · have hj' : j=k := by omega
    have hm' : m=l := by omega
    subst j m
    have hl := Real.log_le_log (show 0 < (Y.card:ℝ) by exact_mod_cast card_pos.mpr hn)
      (show (Y.card:ℝ) ≤ W.card by exact_mod_cast card_le_card hy)
    linarith only [hg.support hs.swap,mul_le_mul_of_nonneg_left hl hu]

lemma sorted_bound (hT : Safe T) (h : C.Bad W k l) (hw : W.Nonempty) (hg : Track k l g)
    (he : Earlier V T (k+l)) : log W.card ≤ T+g := by
  have ht := hT.1
  by_contra! hb
  have hw' : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  have hn : T < (k:ℝ)+l := by linarith only [hg.nn,hb,log_size h hw]
  have hm : T < (W.card:ℝ) := by linarith only [hg.nn,hb,Real.log_le_sub_one_of_pos hw']
  have hr := make_record h hw hg (by linarith) he hb
  rcases hg with ⟨hlo,rfl⟩|⟨j,hj,rfl⟩
  · linarith only [first_bound h hw hlo,hb,ht]
  have hn' : 401 ≤ k+l := by exact_mod_cast (ht.trans hn.le)
  have hl := h.2.pos
  obtain ⟨g',hp,i,ha,hs⟩ := slope_selection hj hl hn'
  obtain ⟨_,hi,_⟩ := ha.atPoint
  apply hT.2 i hi.1 hi.2.1 C W k l _ hr ha _ hn hm
  constructor
  intro v hv
  let Y := C.cut W false v
  change (Y.card:ℝ)/W.card ≤ _
  rcases Y.eq_empty_or_nonempty with hy|hy
  · rw [hy,card_empty,Nat.cast_zero,zero_div]
    exact (exp_pos _).le
  have hy' : 0 < (Y.card:ℝ) := by exact_mod_cast card_pos.mpr hy
  have hu := he k (l-1) (by omega) C Y (h.blue hv) hy g' (Or.inl hp)
  rw [← Real.log_le_iff_le_exp (div_pos hy' hw'),Real.log_div hy'.ne' hw'.ne']
  linarith only [hu,hb,hs]

theorem uniform_bound (hT : Safe T) (h : C.Bad W k l) (hw : W.Nonempty)
    (hg : Track k l g ∨ Track l k g) : log W.card ≤ T+g := by
  induction hn : k+l using Nat.strong_induction_on generalizing k l C W g with
  | h n ih =>
    have he : Earlier V T n := fun j m hlt C' Y h' hw' g' hg' =>
      ih (j+m) hlt h' hw' hg' rfl
    subst n
    rcases hg with hg|hg
    · exact sorted_bound hT h hw hg he
    · exact sorted_bound hT h.swap hw hg (by rw [Nat.add_comm]; exact he)

end Overlaps.Cert
