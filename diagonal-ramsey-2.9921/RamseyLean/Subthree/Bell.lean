import Subthree.Barrier

/-! A normal quantile z and density value φ(z), with the three
continuous extensions at the endpoints needed for the comparison. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open Set Barrier

structure Bell where
  z : ℝ → ℝ
  ϕ : ℝ → ℝ
  pos : ∀ x ∈ Ioo (0:ℝ) 1, 0 < ϕ x
  left : ϕ 0 = 0
  right : ϕ 1 = 0
  c0 : ContinuousOn ϕ (Icc 0 1)
  c1 : ContinuousOn (fun x => ϕ x * z x) (Icc 0 1)
  c2 : ContinuousOn (fun x => ϕ x * (z x)^2) (Icc 0 1)
  dz : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt z (1/ϕ x) x
  de : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt ϕ (-z x) x

namespace Bell
variable (b : Bell) (a : ℝ)

def upper : Curve where
  g x := b.ϕ x * P a (b.z x)
  v x := V a (b.z x)
  acc x := W a (b.z x) / b.ϕ x
  cont := by
    have h := ((b.c0.add (b.c1.mul_const (a/3))).add
      (b.c2.mul_const (a^2/24))).sub (b.c0.mul_const (a^2/9))
    exact h.congr (fun x _ => by simp only [P,Pi.add_apply,Pi.sub_apply]; ring)
  left := by rw [b.left,zero_mul]
  right := by rw [b.right,zero_mul]
  first := by
    intro x hx
    have hp := b.pos x hx
    convert (b.de x hx).mul ((derivP a (b.z x)).comp x (b.dz x hx)) using 1
    · rfl
    simp only [V,Function.comp_apply]
    field_simp
    ring
  second := by
    intro x hx
    convert (derivV a (b.z x)).comp x (b.dz x hx) using 1
    · rfl
    ring

theorem bound {q : Curve} {a x : ℝ} (ha : a^2 ≤ 1/3)
    (hq : ∀ y ∈ Ioo (0:ℝ) 1, q.acc y < 0 ∧ q.residual a y = 0)
    (hx : x ∈ Icc (0:ℝ) 1) : q.g x ≤ b.ϕ x * P a (b.z x) := by
  apply Curve.compare (h := b.upper a) hq _ hx
  intro y hy
  have hp := b.pos y hy
  refine ⟨(mul_pos hp (positive ha)).le,?_⟩
  dsimp only [Curve.residual,upper]
  rw [mul_comm (b.ϕ y),mul_assoc,mul_div_cancel₀ _ hp.ne']
  exact algebra ha

end Bell
end Subthree.Regular
