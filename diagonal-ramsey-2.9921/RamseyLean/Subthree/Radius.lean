import Subthree.BallPrice
import Subthree.MomentBox

/-! Control any subset of the selector coordinates by a radial
truncation. Only a one-dimensional gamma integral is needed. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open Set

lemma GammaData.unit {a p : ℝ} (u : GammaData a) (hp : p ∈ Ioo (0:ℝ) 1) :
    u.theta p ≤ 1 := by
  let G := fun x => x - a*u.curve.g x
  have hc : ContinuousOn G (Icc 0 p) :=
    continuousOn_id.sub ((u.curve.cont.mono (Icc_subset_Icc le_rfl hp.2.le)).const_mul a)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope G
    (fun x => 1-a*u.curve.v x) hp.1 hc (by
      intro x h
      exact (hasDerivAt_id' x).fun_sub ((u.curve.first x
        ⟨h.1,h.2.trans hp.2⟩).const_mul a))
  have h₁ := u.pos
  have h₂ := u.support x ⟨hx.1,hx.2.trans hp.2⟩
  have hn : 0 ≤ (G p - G 0)/(p-0) := by
    rw [← he]
    dsimp only [GammaData.curve]
    rw [mul_div_cancel₀ _ h₁.ne']
    linarith only [mul_nonneg (sq_nonneg a) h₂.le]
  have h := (le_div_iff₀ (sub_pos.mpr hp.1)).mp hn
  rw [zero_mul] at h
  dsimp only [G,GammaData.curve] at h
  rw [u.left,zero_div,mul_zero,sub_zero,sub_zero,mul_div_cancel₀ _ h₁.ne'] at h
  exact (div_le_one hp.1).mpr (sub_nonneg.mp h)

def Frame.radius {n : ℕ} (G : Frame n) (s : Finset (Fin n)) (w : G.Ω) :=
  (∑ i ∈ s, (G.W i w)^2)/2

/-- At the p-quantile y, the lower partial first moment of a rate-one
gamma variable of shape ν is ν(p-Q(y)). -/
def Radial (g : Family) :=
  ∀ (n : ℕ) (G : Frame n), G.Moments → ∀ (s : Finset (Fin n)) (hs : 0 < s.card),
    ∀ p ∈ Ioo (0:ℝ) 1,
      let u := g s.card hs
      let Y := fun w => max (u.y p-G.radius s w) 0
      Integrable Y G.μ ∧ (∫ w, Y w ∂G.μ) =
        u.y p*p - (s.card:ℝ)/2*(p-u.Q (u.y p))

namespace Box
variable {n : ℕ} {d : ℝ} {g : Family} {y : Fin n → ℝ}

lemma score_subset (G : Frame n) (s : Finset (Fin n)) (w : G.Ω) :
    G.score 0 0 (fun i => if i ∈ s then 1 else 0) w =
      s.card - 2*G.radius s w := by
  simp only [Frame.score,zero_mul,zero_add,ite_mul,one_mul,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul,mul_one,Frame.radius]
  ring

theorem sum_bound (hg : Radial g) (hd : d ∈ Ioo (0:ℝ) 1) (hy : y ∈ realized n d)
    (s : Finset (Fin n)) (hs : 0 < s.card) :
    ∑ i ∈ s, y i ≤ s.card * (g s.card hs).theta d := by
  obtain ⟨hn,⟨v⟩⟩ := hy
  let u := g s.card hs
  let a : Fin n → ℝ := fun i => if i ∈ s then 1 else 0
  have he := v.cross 0 0 a
  have ha := hg n v.G v.moments s hs d hd
  let Y := fun w => max (u.y d-v.G.radius s w) 0
  have hb := v.mean.1.const_mul ((s.card:ℝ)-2*u.y d)
  have hc : Integrable Y v.G.μ := ha.1
  have hh : (∫ w, v.H w * v.G.score 0 0 a w ∂v.G.μ) ≤
      ∫ w, ((s.card:ℝ)-2*u.y d)*v.H w + 2*Y w ∂v.G.μ := by
    apply integral_mono_ae he.1 (hb.add (hc.const_mul _))
    filter_upwards [v.range] with w hw
    unfold a
    rw [score_subset,Pi.add_apply]
    have h₁ : u.y d - v.G.radius s w ≤ Y w := le_max_left _ _
    have h₂ : 0 ≤ Y w := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_left h₁ hw.1,mul_le_of_le_one_left h₂ hw.2]
  rw [he.2,integral_add hb (hc.const_mul _),integral_const_mul,v.mean.2,
    integral_const_mul] at hh
  have hi : (∫ w, Y w ∂v.G.μ) = u.y d*d - (s.card:ℝ)/2*(d-u.Q (u.y d)) := ha.2
  rw [hi] at hh
  simp only [a,ite_mul,one_mul,zero_mul,zero_add,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter] at hh
  rw [GammaData.theta,← mul_div_assoc,le_div_iff₀ hd.1]
  change _ ≤ (s.card:ℝ)*u.Q (u.y d)
  linarith only [hh]

end Box
end Subthree.Regular
