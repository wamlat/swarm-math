import Subthree.FeeSeries

/-! Finite Gaussian coordinates and a selector of mass d. The selector
is allowed to take values in [0,1] (conditional probability of selecting
a sample). The normal law is specified by its joint Laplace transform.
We include the second moment identity for affine combinations of the
centred score functions in the data used to realize a profile. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open scoped ENNReal

structure Profile where
  n : ℕ
  b : ℝ
  θ : Fin n → ℝ
  hb : 0 ≤ b
  hθ : ∀ i, 0 ≤ θ i

structure Frame (n : ℕ) where
  Ω : Type
  space : MeasurableSpace Ω
  μ : @Measure Ω space
  prob : IsProbabilityMeasure μ
  Z : Ω → ℝ
  W : Fin n → Ω → ℝ
  measZ : Measurable Z
  measW : ∀ i, Measurable (W i)
  law : ∀ (v : ℝ) (a : Fin n → ℝ),
    (∫⁻ w, ENNReal.ofReal (exp (v * Z w + ∑ i, a i * W i w)) ∂μ) =
    ENNReal.ofReal (exp ((v^2 + ∑ i, (a i)^2)/2))

attribute [instance] Frame.space Frame.prob

namespace Frame
variable {n : ℕ} (G : Frame n)

def score (c v : ℝ) (a : Fin n → ℝ) (w : G.Ω) :=
  c + v * G.Z w + ∑ i, a i * (1 - (G.W i w)^2)

def Moments : Prop := ∀ c v a,
  Integrable (fun w => (G.score c v a w)^2) G.μ ∧
  (∫ w, (G.score c v a w)^2 ∂G.μ) = c^2 + v^2 + 2 * ∑ i, (a i)^2

end Frame

structure Selection (p : Profile) (d : ℝ) where
  G : Frame p.n
  moments : G.Moments
  H : G.Ω → ℝ
  range : ∀ᵐ w ∂G.μ, 0 ≤ H w ∧ H w ≤ 1
  mean : Integrable H G.μ ∧ (∫ w, H w ∂G.μ) = d
  cross : ∀ c v a, Integrable (fun w => H w * G.score c v a w) G.μ ∧
    (∫ w, H w * G.score c v a w ∂G.μ) = d * (c + v * p.b + ∑ i, a i * p.θ i)

namespace Selection
variable {p : Profile} {d e : ℝ} (s : Selection p d)

def thin (he : 0 < e) (hd : e ≤ d) : Selection p e where
  G := s.G
  moments := s.moments
  H w := (e/d)*s.H w
  range := by
    have hd' := he.trans_le hd
    filter_upwards [s.range] with w hw
    exact ⟨mul_nonneg (by positivity) hw.1,
      (mul_le_of_le_one_right (by positivity) hw.2).trans ((div_le_one hd').mpr hd)⟩
  mean := by
    refine ⟨s.mean.1.const_mul _,?_⟩
    rw [integral_const_mul,s.mean.2,div_mul_cancel₀ _ (he.trans_le hd).ne']
  cross := by
    intro c v a
    simp only [mul_assoc]
    refine ⟨(s.cross c v a).1.const_mul _,?_⟩
    rw [integral_const_mul,(s.cross c v a).2,← mul_assoc,div_mul_cancel₀ _ (he.trans_le hd).ne']

include s in
theorem unit (hd : 0 < d) (i : Fin p.n) : p.θ i ≤ 1 := by
  let a : Fin p.n → ℝ := fun j => if i = j then 1 else 0
  have hi := s.cross 0 0 a
  have h : (∫ w, s.H w * s.G.score 0 0 a w ∂s.G.μ) ≤ (∫ w, s.H w ∂s.G.μ) := by
    refine integral_mono_ae hi.1 s.mean.1 ?_
    filter_upwards [s.range] with w hw
    apply mul_le_of_le_one_right hw.1
    simp [Frame.score,a,ite_mul,sq_nonneg]
  rw [hi.2,s.mean.2] at h
  simpa [a,ite_mul] using (mul_le_mul_iff_right₀ hd).mp (h.trans_eq (mul_one d).symm)

include s in
/-- Bessel's inequality, obtained by expanding the squared error
of the affine projection. The selector may be randomized. -/
theorem bessel (hd : 0 < d) :
    p.b^2 + (∑ i, (p.θ i)^2)/2 ≤ (1-d)/d := by
  let a (i : Fin p.n) := p.θ i/2
  let T := s.G.score 1 p.b a
  have hx := s.cross 1 p.b a
  have hy := s.moments 1 p.b a
  have h : (∫ w, 2*d*(s.H w * T w) ∂s.G.μ) ≤
      (∫ w, s.H w + d^2*(T w)^2 ∂s.G.μ) := by
    refine integral_mono_ae (hx.1.const_mul _) (s.mean.1.add (hy.1.const_mul _)) ?_
    filter_upwards [s.range] with w hw
    change 2*d*(s.H w * T w) ≤ s.H w + d^2*(T w)^2
    nlinarith only [sq_nonneg (s.H w - d * T w),mul_le_of_le_one_right hw.1 hw.2]
  dsimp only [T] at h
  rw [integral_const_mul,hx.2,integral_add s.mean.1 (hy.1.const_mul _),s.mean.2,
      integral_const_mul,hy.2] at h
  have h₁ : (∑ i, a i * p.θ i) = (∑ i, (p.θ i)^2)/2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by dsimp [a]; ring
  have h₂ : (∑ i, (a i)^2) = (∑ i, (p.θ i)^2)/4 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by dsimp [a]; ring
  rw [h₁,h₂] at h
  rw [le_div_iff₀ hd,← mul_le_mul_iff_right₀ hd]
  linarith only [h]

end Selection

end Subthree.Regular
