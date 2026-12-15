import Subthree.MidpointBound

/-! Explicit bounds for the first two divided differences and for
the two possible mass directions. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Span
variable (s : Span) {z : ℂ} {a b : ℝ}

def B2 (z : ℂ) := if 0 < s.mid then
    min (s.crude z 3) (‖second z s.mid‖ + 3*(s.radius*s.crude z 4))
  else s.crude z 3
def B1 (z : ℂ) := if 0 < s.mid then
    min (s.crude z 2) (‖first z s.mid‖ + 2*(s.radius*s.B2 z))
  else s.crude z 2
def B0 (z : ℂ) :=
  min (s.crude z 1) (‖H z s.mid‖+s.radius*s.B1 z)
def contrast (z : ℂ) :=
  min (s.B0 z + ‖z‖^2/2) (‖H z s.mid-z^2/2‖+s.radius*s.B1 z)

lemma B2_ok (hz : z.re ∈ Ico (0:ℝ) 1) : s.Bounds z 3 (s.B2 z) := by
  rw [B2]
  split
  · rename_i hn
    apply (s.bare hz 3).minimum
    have he := (s.bare hz (3+1)).improve hz
    simpa only [List.replicate_succ,List.replicate_zero,Nat.cast_ofNat,
      second_eq hz (s.subset s.mid_mem) hn] using he
  exact s.bare hz _

lemma B1_ok (hz : z.re ∈ Ico (0:ℝ) 1) : s.Bounds z 2 (s.B1 z) := by
  rw [B1]
  split
  · rename_i hn
    apply (s.bare hz 2).minimum
    have he := (s.B2_ok hz).improve hz
    simpa only [List.replicate_succ,List.replicate_zero,Nat.cast_ofNat,
      first_eq hz (s.subset s.mid_mem) hn] using he
  exact s.bare hz _

lemma B0_ok (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ s.region) :
    ‖H z a‖ ≤ s.B0 z := by
  have he : s.Bounds z 1 (s.B0 z) := by
    apply (s.bare hz 1).minimum
    simpa [List.replicate,mixed_one] using (s.B1_ok hz).improve hz
  rw [← mixed_one]
  exact he [a] rfl (by simpa)

lemma change (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ s.region) (hb : b ∈ s.region) :
    ‖H z a - H z b‖ ≤ |a-b| * s.B1 z := by
  rw [← mixed_one,← mixed_one]
  exact mixed_lip hz (s.subset ha) (s.subset hb) empty
    (s.B1_ok hz [a,b] rfl (by simp [ha,hb]))

lemma contrast_ok (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ s.region) :
    ‖H z a-z^2/2‖ ≤ s.contrast z := by
  apply le_min
  · apply (norm_sub_le _ _).trans
    rw [norm_div,norm_pow,Complex.norm_ofNat]
    exact add_le_add (s.B0_ok hz ha) le_rfl
  rw [add_comm]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (H z s.mid) _).trans
  exact add_le_add ((s.change hz ha s.mid_mem).trans
    (mul_le_mul_of_nonneg_right (s.mid_dist ha) (s.B1_ok hz).nn)) le_rfl

lemma interpolate (hz : z.re ∈ Ico (0:ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖H z (blend t s.c s.d) - chord t (H z s.c) (H z s.d)‖ ≤ (s.d-s.c)^2 * s.B2 z / 4 := by
  have hu := blend_mem ht s.le
  apply H_chord_bound hz (s.subset (left_mem_Icc.mpr s.le)) (s.subset (right_mem_Icc.mpr s.le))
    (s.subset hu) ht rfl
  apply s.B2_ok hz _ rfl
  simp [region,hu.1,hu.2,s.le]

end Span

end Cells

end Sampling

end Subthree.Marginal.Extreme
