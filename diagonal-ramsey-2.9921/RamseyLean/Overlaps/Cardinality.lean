module

public import Overlaps.Uniform

/-! Absorbing the additive constant uniformly in the two clique sizes. -/

@[expose] public section
noncomputable section
namespace Overlaps.Cert
open Bounds Real Filter Set

def target (k l : ℕ) := 1.14254 * √((k:ℝ)*l)

lemma scale_sqrt {k l : ℕ} {x : ℝ} (hx : ((k:ℝ)+l)*x = l) :
    ((k:ℝ)+l) * √(x*(1-x)) = √((k:ℝ)*l) := by
  have h : ((k:ℝ)+l)^2*(x*(1-x)) = (k:ℝ)*l := by
    calc
      _ = ((k:ℝ)+l)*x * ((k:ℝ)+l - ((k:ℝ)+l)*x) := by ring
      _ = _ := by rw [hx];ring
  rw [← h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

lemma segment_gap {i : ℕ} (hi : 4 ≤ i) (hi' : i < 200) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k l : ℕ, 0 < k+l → core k l i →
      ((k:ℝ)+l)*δ ≤ target k l - line i k l := by
  let X := fun t => mix (x i) (x (i+1)) t
  let G := fun t => mix (F i) (F (i+1)) t
  let f := fun t => 1.14254 * √(X t*(1-X t)) - G t
  have hc : Continuous f := by unfold f X G mix; fun_prop
  obtain ⟨v,hv,hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMinOn
    ⟨0,le_rfl,zero_le_one⟩ hc.continuousOn
  have hf : 0 < f v := by
    unfold f X G
    rw [F_knot hi (by omega),F_knot (by omega : 4 ≤ i+1) (by omega)]
    exact sub_pos.mpr (profile_upper hi (by omega) hv.1 hv.2).2
  refine ⟨f v,hf,?_⟩
  intro k l hn hkl
  have hn' : 0 < (k:ℝ)+l := by exact_mod_cast hn
  obtain ⟨t,ht,ht',hx,hg⟩ := hkl.coords hn'
  apply le_trans (mul_le_mul_of_nonneg_left (hm (show t ∈ Icc (0:ℝ) 1 from ⟨ht,ht'⟩)) hn'.le)
  unfold f G X target
  rw [mul_sub,hg,mul_left_comm,scale_sqrt hx]

def Long (T : ℝ) (n : ℕ) := ∀ k l i, k+l = n → core k l i → log 2+T+line i k l < target k l

theorem eventually_long (T : ℝ) : ∀ᶠ n in atTop, Long T n := by
  have ha : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Ico (4:ℕ) 200,
      ∀ k l, k+l = n → core k l i → log 2+T+line i k l < target k l := by
    apply (eventually_all_finite (Set.finite_Ico _ _)).mpr
    intro i hi
    obtain ⟨δ,hd,hg⟩ := segment_gap hi.1 hi.2
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop ((log 2+T)/δ)),eventually_gt_atTop 0] with n hn hn'
    intro k l he hk
    have hh := (div_lt_iff₀ hd).mp hn
    rw [← he,Nat.cast_add] at hh
    linarith only [hh,hg k l (he ▸ hn') hk]
  filter_upwards [ha] with n hn
  intro k l i e h
  exact hn i ⟨h.1,h.2.1⟩ k l e h

variable {V : Type} [Fintype V] [DecidableEq V] {C : Colour V} {W : Finset V}
    {k l : ℕ} {T : ℝ}

lemma sorted_card_bound (hT : Safe T) (hn : Long T (k+l)) (h : C.Bad W k l) (hl : l ≤ k) :
    (W.card:ℝ)+1 < exp (target k l) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast h.1.pos
  have hl' : 0 < (l:ℝ) := by exact_mod_cast h.2.pos
  have hsum : 0 < (k:ℝ)+l := by positivity
  rcases le_total (100*l) (k+l) with hs|hs
  · have hs' : 100*(l:ℝ) ≤ (k:ℝ)+l := by exact_mod_cast hs
    have hu := small_entropy (div_pos hl' hsum)
      ((div_le_iff₀ hsum).mpr (by linarith only [hs']))
    apply (entropy_bound h).trans_lt
    rw [Real.exp_lt_exp]
    have he := mul_lt_mul_of_pos_left hu hsum
    rw [scale_sqrt (mul_div_cancel₀ (l:ℝ) hsum.ne')] at he
    unfold target
    linarith only [he,Real.sqrt_nonneg ((k:ℝ)*l)]
  have hpos : 0 < k+l := by exact_mod_cast hsum
  obtain ⟨i,hi⟩ := find_core hl hpos hs
  rcases W.eq_empty_or_nonempty with hw|hw
  · rw [hw,Finset.card_empty,Nat.cast_zero,zero_add,Real.one_lt_exp_iff]
    unfold target; positivity
  have hw' : 1 ≤ (W.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hw
  have hu := uniform_bound (g := line i k l) hT h hw (Or.inl (Or.inr ⟨i,hi,rfl⟩))
  have hx : log (2*W.card) < target k l := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith only [hu, hn k l i rfl hi]
  apply lt_of_le_of_lt (by linarith only [hw'] : (W.card:ℝ)+1 ≤ 2*W.card)
  exact (Real.log_lt_iff_lt_exp (by linarith)).mp hx

/-- Every avoiding colouring has at least one vertex fewer than the
real threshold, uniformly over the positive clique sizes. -/
theorem eventual_card :
    ∃ N : ℕ, ∀ k l : ℕ, N ≤ k+l → ∀ {V : Type} [Fintype V] [DecidableEq V]
      (C : Colour V) (W : Finset V), C.Bad W k l →
      (W.card:ℝ)+1 < exp (1.14254 * √((k:ℝ)*l)) := by
  obtain ⟨T,hT⟩ := exists_safe
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_long T)
  refine ⟨N,?_⟩
  intro k l hn V inst de C W h
  rcases le_total l k with hl|hl
  · exact sorted_card_bound hT (hN _ hn) h hl
  · rw [mul_comm (k:ℝ)]
    exact sorted_card_bound hT (hN _ (by rwa [Nat.add_comm])) h.swap hl

end Overlaps.Cert
