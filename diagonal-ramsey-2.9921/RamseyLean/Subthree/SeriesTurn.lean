import Subthree.SeriesPoint

/-! Exact quarter turns and reflection of integer coordinates. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

def neg (a : ℕ) := 2*center-a
def Point.reflect (p : Point) : Point := ⟨p.r,neg p.i⟩
def Point.turn (p : Point) : Point := ⟨neg p.i,p.r⟩

def Point.turns (p : Point) : ℕ → Point
  | 0 => p
  | n+1 => (p.turns n).turn

def Point.rotate (p : Point) (n : ℕ) := p.turns (n%4)

lemma read_neg {a : ℕ} (h : a ≤ 2*center) : read (neg a) = -read a := by
  rw [neg,read,read,Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat]
  ring

namespace Point
variable {p : Point}

lemma Fits.reflect (h : p.Fits) : p.reflect.Fits := ⟨h.1,Nat.sub_le _ _⟩
lemma Fits.turn (h : p.Fits) : p.turn.Fits := ⟨Nat.sub_le _ _,h.1⟩
lemma Fits.turns (h : p.Fits) (n : ℕ) : (p.turns n).Fits := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.turn

lemma Fits.rotate (h : p.Fits) (n : ℕ) : (p.rotate n).Fits := h.turns _

lemma v_reflect (h : p.Fits) : p.reflect.v = conj p.v := by
  apply Complex.ext <;> simp only [Complex.conj_re,Complex.conj_im,re,im,reflect,read_neg h.2]

lemma v_turn (h : p.Fits) : p.turn.v = p.v*Complex.I := by
  apply Complex.ext <;> simp [re,im,turn,read_neg h.2]

lemma v_turns (h : p.Fits) (n : ℕ) : (p.turns n).v = p.v*Complex.I^n := by
  induction n with
  | zero => simp [turns]
  | succ n ih => rw [turns,v_turn (h.turns _),ih,pow_succ,mul_assoc]

lemma v_rotate (h : p.Fits) (n : ℕ) : (p.rotate n).v = p.v*Complex.I^n := by
  rw [rotate,v_turns h,← Complex.I_pow_eq_pow_mod]

end Point

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
