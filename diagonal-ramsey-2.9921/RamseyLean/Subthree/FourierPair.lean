import Subthree.CornerError

/-! Pairing the two transforms with the fixed phase. Complex
conjugation preserves real interpolation on the second side. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

def pairAt (p : Form) (x : ℝ) (u v : ℂ) :=
  (phaseAt p.z x * u * conj v).re

variable (p : Form) (x : ℝ)

lemma pairAt_left (r : ℝ) (u v w : ℂ) :
    pairAt p x (chord r u v) w = blend r (pairAt p x u w) (pairAt p x v w) := by
  simp only [pairAt,blend,chord,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma pairAt_right (r : ℝ) (u v w : ℂ) :
    pairAt p x u (chord r v w) = blend r (pairAt p x u v) (pairAt p x u w) := by
  simp only [pairAt,blend,chord,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

lemma pairAt_error {u v f g : ℂ} {M N A B : ℝ} (hu : ‖u‖ ≤ M) (hg : ‖g‖ ≤ N)
    (ha : ‖u-f‖ ≤ A) (hb : ‖v-g‖ ≤ B) :
    pairAt p x f g - (A*N+M*B) ≤ pairAt p x u v := by
  rw [sub_le_comm, pairAt, pairAt, ← Complex.sub_re]
  apply ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
  apply (norm_sub_le_norm_sub_add_norm_sub _ (phaseAt p.z x*u*conj g) _).trans
  rw [← sub_mul,← mul_sub,← mul_sub,← map_sub,norm_mul,norm_mul,norm_mul,norm_mul,
    phase_norm,one_mul,one_mul,RCLike.norm_conj,RCLike.norm_conj,norm_sub_rev f,norm_sub_rev g]
  exact add_le_add (mul_le_mul ha hg (norm_nonneg _) ((norm_nonneg _).trans ha))
    (mul_le_mul hu hb (norm_nonneg _) ((norm_nonneg _).trans hu))

def lossAt (X Y : Cell) :=
  X.error (Kernel.line p.s x) * Y.M (Kernel.line p.t x) +
    X.M (Kernel.line p.s x) * Y.error (Kernel.line p.t x)

def envelope (X Y : Cell) :=
  X.M (Kernel.line p.s x) * Y.M (Kernel.line p.t x)

lemma cell_pair (X Y : Cell) {r t v w : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    pairAt p x (X.corners (Kernel.line p.s x) r t) (Y.corners (Kernel.line p.t x) v w)
      - lossAt p x X Y ≤ (entry p (X.point r t) (Y.point v w) x).re :=
  pairAt_error p x (X.phi_bound (strip p.hs x) hr ht) (Y.corners_norm (strip p.ht x) hv hw)
    (X.interpolate (strip p.hs x) hr ht) (Y.interpolate (strip p.ht x) hv hw)

lemma cell_envelope (X Y : Cell) {r t v w : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    amplitude p (X.point r t) (Y.point v w) x ≤ envelope p x X Y :=
  mul_le_mul (X.phi_bound (strip p.hs x) hr ht) (Y.phi_bound (strip p.ht x) hv hw)
    (norm_nonneg _) (X.M_pos _).le

end Cells

end Sampling

end Subthree.Marginal.Extreme
