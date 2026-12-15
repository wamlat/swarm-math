import Subthree.GammaAtom

/-! Positive factors and the increasing affine change of coordinate
in the third derivative. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

open Kernel

def baseFn (s D u : ℝ) : ℂ :=
  ((weight u * exp (-D*u^2):ℝ):ℂ) * Kernel.line s u ^ 3

def GammaOrder : Prop :=
  ∀ s ∈ Ico (0:ℝ) 1, ∀ D : ℝ, 0 < D → ∀ l, Legal l →
    Good (fun u => baseFn s D u * packet l u)

def gain (p : Form) (a x : ℝ) := (2*π)⁻¹ * exp (a+p.offset+base p.s*x)
def shift (p : Form) (z x : ℝ) := z-p.z+(1-p.s)*x

lemma gain_pos (p : Form) (a x : ℝ) : 0 < gain p a x := by unfold gain; positivity

lemma shift_mono (p : Form) (z : ℝ) : StrictMono (shift p z) := by
  intro x y h
  exact add_lt_add_right (mul_lt_mul_of_pos_left h (sub_pos.mpr p.hs.2)) _

lemma carrier_transform (p : Form) (a D z δ x u : ℝ) :
    carrier a D z u * Complex.exp (phase p δ u) * Complex.exp (Kernel.line p.s u * x) =
      ((exp (a+p.offset+base p.s*x):ℝ):ℂ) * ((exp (-(δ+D)*u^2):ℝ):ℂ) *
        oscillation (shift p z x) u := by
  unfold carrier phase Kernel.line oscillation shift
  simp only [Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

variable {p : Form} {a D z δ : ℝ} {l : List (ℝ × ℝ)} {v w : Action}

lemma wave_factor (he : ∀ u, Complex.exp (K v p.s u) * Complex.exp (K w p.t (-u)) =
    carrier a D z u * packet l u) (x u : ℝ) :
    waveFn p.s (density p δ v w) 3 x u =
      (gain p a x:ℂ) * ((baseFn p.s (δ+D) u * packet l u) * oscillation (shift p z x) u) := by
  rw [waveFn,density,transform,Complex.exp_add,Complex.exp_add,he]
  calc
    _ = ((2*π)⁻¹ * weight u:ℝ) * (packet l u) * Kernel.line p.s u ^ 3 *
        (carrier a D z u * Complex.exp (phase p δ u) * Complex.exp (Kernel.line p.s u * x)) := by ring
    _ = _ := by
      rw [carrier_transform,baseFn,gain]
      simp only [Complex.ofReal_mul]
      ring

lemma third_factor (hs : Signal p.s (density p δ v w))
    (he : ∀ u, Complex.exp (K v p.s u) * Complex.exp (K w p.t (-u)) =
      carrier a D z u * packet l u) (x : ℝ) :
    Third p δ v w x = gain p a x *
      readout (fun u => baseFn p.s (δ+D) u * packet l u) (shift p z x) := by
  have hh : (∫ u, (waveFn p.s (density p δ v w) 3 x u).re) = Third p δ v w x :=
    integral_re (hs.wave_int 3 x)
  rw [← hh,readout,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by
    dsimp only
    rw [wave_factor he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rfl


end Inverse

end Subthree.Marginal.Extreme
