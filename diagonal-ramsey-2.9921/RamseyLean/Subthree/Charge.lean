import Subthree.Selector

/-! The regular cost is a single supremum taken over all finite
profiles. It is antitone in density and has quadratic scaling. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

variable {p : Profile} {d e t r u : ℝ}

def Profile.price (p : Profile) (t : ℝ) :=
  (t^2 * p.b^2 + ∑ i, f (t * p.θ i))/2

lemma Selection.price_bound (h : Selection p d) (hd : 0 < d)
    (ht : 0 ≤ t) (ht' : t < 1) :
    p.price t ≤ (t^2 + f t)*((1-d)/d) := by
  have hf := f_nn ht'
  have hq : (∑ i, f (t * p.θ i)) ≤ f t * ∑ i, (p.θ i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm t,mul_comm (f t)]
    exact f_scale ht ht' (p.hθ i) (h.unit hd i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.bessel hd) (by positivity))
  unfold Profile.price
  have hsq : 0 ≤ ∑ i, (p.θ i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith only [hq,mul_nonneg hf (sq_nonneg p.b),
    mul_nonneg (sq_nonneg t) hsq,mul_nonneg (sq_nonneg t) (sq_nonneg p.b)]

lemma Selection.price_scaled (h : Selection p d) (hd : 0 < d)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    p.price (u*t) ≤ u^2*p.price t := by
  have hs : (∑ i, f (u * t * p.θ i)) ≤ u^2 * ∑ i, f (t * p.θ i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_assoc]
    exact f_scale (mul_nonneg ht (p.hθ i))
      ((mul_le_of_le_one_right ht (h.unit hd i)).trans_lt ht') hu hu'
  unfold Profile.price
  linarith only [hs]

def values (d t : ℝ) : Set ℝ :=
  {v | v = 0 ∨ ∃ p : Profile, Nonempty (Selection p d) ∧ v = p.price t}

def cost (d t : ℝ) := sSup (values d t)

lemma zero_mem (d t : ℝ) : 0 ∈ values d t := Or.inl rfl

lemma bounded (hd : 0 < d) (ht : 0 ≤ t) (ht' : t < 1) : BddAbove (values d t) := by
  refine ⟨max 0 ((t^2 + f t)*((1-d)/d)),?_⟩
  rintro v (rfl|⟨p,⟨h⟩,rfl⟩)
  · exact le_max_left _ _
  · exact le_max_of_le_right (h.price_bound hd ht ht')

lemma cost_nn (hd : 0 < d) (ht : 0 ≤ t) (ht' : t < 1) : 0 ≤ cost d t :=
  le_csSup (bounded hd ht ht') (zero_mem d t)

lemma Selection.paid (h : Selection p d) (hd : 0 < d) (ht : 0 ≤ t)
    (ht' : t < 1) : p.price t ≤ cost d t :=
  le_csSup (bounded hd ht ht') (show p.price t ∈ values d t from Or.inr ⟨p,⟨h⟩,rfl⟩)

lemma cost_le {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ p : Profile, Selection p d → p.price t ≤ k) : cost d t ≤ k := by
  apply csSup_le ⟨0,zero_mem d t⟩
  rintro v (rfl|⟨p,⟨s⟩,rfl⟩)
  · exact hk
  · exact h p s

theorem thinning (he : 0 < e) (hd : e ≤ d) (ht : 0 ≤ t) (ht' : t < 1) :
    cost d t ≤ cost e t := by
  apply cost_le (cost_nn he ht ht')
  intro p h
  exact (h.thin he hd).paid he ht ht'

theorem scales : Scales cost := by
  intro d hd _ t ht ht' r hr hr'
  have hv := cost_nn hd ht.le ht'
  apply cost_le (by positivity)
  intro p s
  have h := (s.price_scaled hd ht.le ht' (div_nonneg hr ht.le)
    ((div_le_one ht).mpr hr')).trans (mul_le_mul_of_nonneg_left
      (s.paid hd ht.le ht') (sq_nonneg _))
  rw [div_mul_cancel₀ _ ht.ne'] at h
  exact h.trans_eq (by ring)

end Subthree.Regular
