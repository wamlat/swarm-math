import Subthree.TiltTangent

/-! An angular split can be averaged over arbitrary positive radii.
The angular mean identity is used only after integration against
the radius. No convexity or inversion of the mean is needed. -/
noncomputable section
namespace Subthree.Regular.Tilt
open Real MeasureTheory Filter Set
open scoped Topology

variable {k : ℕ} {c u : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

def portion (k : ℕ) (c t : ℝ) := t * mean (Angular.law k) (c*t)

lemma mixture (hu : Range ((k:ℝ)+1) u) (hc : 0 < c)
    (hp : ∀ᵐ t ∂ν, 0 < t) (h₁ : Integrable (fun t => t) ν)
    (h₂ : Integrable (fun t => t^2) ν) (h₃ : Integrable (portion k c) ν)
    (he : (∫ t, portion k c t ∂ν) = u * ∫ t, t ∂ν) :
    threshold ((k:ℝ)+1) u * (∫ t, t ∂ν) < c * ∫ t, t^2 ∂ν := by
  let p := threshold ((k:ℝ)+1) u
  let a := Tangent.slopeAt ((k:ℝ)+1) u
  let f := fun t => c*t^2 - ((p-a*u)*t + a*portion k c t)
  have hh : Integrable (fun t => (p-a*u)*t + a*portion k c t) ν :=
    (h₁.const_mul _).add (h₃.const_mul _)
  have hi : Integrable f ν := (h₂.const_mul _).sub hh
  have hf : ∀ᵐ t ∂ν, 0 < f t := by
    filter_upwards [hp] with t ht
    have hl : p + a * (mean (Angular.law k) (c*t) - u) < c*t :=
      angular_line k hu (mul_pos hc ht)
    unfold f portion
    linarith only [mul_lt_mul_of_pos_left hl ht]
  have h := positive_integral hi hf
  unfold f at h
  rw [integral_sub (h₂.const_mul _) hh,
    integral_add (h₁.const_mul _) (h₃.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,he] at h
  change p * _ < _
  linarith only [h]

/-- The three integral identities concern the total weighted square
in one coordinate and a group of k+1 coordinates. -/
structure Slice (k : ℕ) (x y τ e : ℝ) where
  law : Measure ℝ
  prob : IsProbabilityMeasure law
  pos : ∀ᵐ t ∂law, 0 < t
  first : (∫ t, t ∂law) = τ*(x+((k:ℝ)+1)*y)
  partialMean : (∫ t, portion k ((1/x-1/y)/2) t ∂law) = τ*x
  second : (∫ t, t^2 ∂law) = (1+e)*(x+((k:ℝ)+1)*y)*(∫ t, t ∂law)
  square : Integrable (fun t => t^2) law

attribute [instance] Slice.prob

lemma proportion {x y n : ℝ} (hn : 1 ≤ n) (hx : 0 < x) (hy : x < y) :
    Range n (x/(x+n*y)) := by
  have h := zero_lt_one.trans_le hn
  have h' := hx.trans hy
  refine ⟨hn,by positivity,sub_pos.mpr ?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_left hy h]

theorem Slice.strict {x y τ e : ℝ} (S : Slice k x y τ e)
    (ht : 0 < τ) (hx : 0 < x) (hy : x < y) :
    2*x*y < e*(((k:ℝ)+1)*y^2+x^2) := by
  let n := (k:ℝ)+1
  have hn : 1 ≤ n := by unfold n; simp
  have hn' := zero_lt_one.trans_le hn
  have hy' := hx.trans hy
  have hu := proportion hn hx hy
  have hc := half_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hx hy))
  have hf : 0 < (∫ t, t ∂S.law) := by rw [S.first]; positivity
  have hi : Integrable (portion k ((1/x-1/y)/2)) S.law :=
    Integrable.of_integral_ne_zero (S.partialMean.trans_ne (mul_pos ht hx).ne')
  have hp : (∫ t, portion k ((1/x-1/y)/2) t ∂S.law) = x/(x+n*y) * ∫ t, t ∂S.law := by
    rw [S.partialMean,S.first]
    change τ*x = x/(x+n*y) * (τ*(x+n*y))
    field_simp
  have h := mixture hu hc S.pos (Integrable.of_integral_ne_zero hf.ne') S.square hi hp
  rw [S.second,← mul_assoc] at h
  have hs := (mul_lt_mul_iff_left₀ hf).mp h
  by_contra! hd
  have he : e*Q n (x/(x+n*y)) ≤ 2*P (x/(x+n*y)) := by
    change e*(n*y^2+x^2) ≤ 2*x*y at hd
    unfold Q P
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hd hn'.le]
  apply hs.not_ge
  refine price hu he ?_
  exact (show (1/x-1/y)/2 * ((1+e)*(x+n*y)) =
    (1+e)*(x+n*y)*(1/x-1/y)/2 by ring).trans (tilt_identity hn' hx hy' e)

end Subthree.Regular.Tilt
