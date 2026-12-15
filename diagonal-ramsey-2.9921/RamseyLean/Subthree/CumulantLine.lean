import Subthree.CumulantBound

/-! Continuity in both scale and frequency along a vertical line. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel


def base (s : ℝ) := (1+s)/2
def line (s u : ℝ) : ℂ := (base s:ℂ) + (((1-s)*u:ℝ):ℂ)*Complex.I

lemma line_re (s u : ℝ) : (line s u).re = base s := by simp [line]
lemma line_im (s u : ℝ) : (line s u).im = (1-s)*u := by simp [line]

variable {s c : ℝ}

lemma base_range (hs : s ∈ Ico (0:ℝ) 1) : base s ∈ Ico (0:ℝ) 1 :=
  ⟨half_pos (add_pos_of_pos_of_nonneg zero_lt_one hs.1) |>.le,
    by unfold base; linarith only [hs.2]⟩

lemma strip (hs : s ∈ Ico (0:ℝ) 1) (u : ℝ) :
    (line s u).re ∈ Ico (0:ℝ) 1 := (line_re s u).symm ▸ base_range hs

def clip (v : ℝ) := max 0 (min v 1)

lemma clip_mem (v : ℝ) : clip v ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

lemma clip_eq {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : clip v = v := by
  rw [clip,min_eq_left hv.2,max_eq_right hv.1]

def extension (s : ℝ) (x : ℝ × ℝ) (v : ℝ) := core (line s x.1) (clip x.2) (clip v)

lemma ext_cont (hs : s ∈ Ico (0:ℝ) 1) : Continuous (Function.uncurry (extension s)) := by
  change Continuous (fun x : (ℝ × ℝ) × ℝ => ((clip x.2):ℂ) *
    ((line s x.1.1)^2/den (line s x.1.1) (clip x.2*clip x.1.2)))
  apply Continuous.mul
  · unfold clip; fun_prop
  apply Continuous.div
  · unfold line; fun_prop
  · unfold den line clip; fun_prop
  exact fun x => ne (strip hs _) (inside (clip_mem _) (clip_mem _))

lemma ext_eq (s u : ℝ) (hc : c ∈ Icc (0:ℝ) 1) :
    H (line s u) c = ∫ v in (0:ℝ)..1, extension s (u,c) v := by
  apply intervalIntegral.integral_congr
  intro v hv
  rw [Set.uIcc_of_le zero_le_one] at hv
  rw [extension,clip_eq hc,clip_eq hv]

lemma cont_scale (hs : s ∈ Ico (0:ℝ) 1) (u : ℝ) :
    ContinuousOn (H (line s u)) (Icc 0 1) := by
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (ext_cont hs) 0 1
  exact (h.comp (continuous_const.prodMk continuous_id)).continuousOn.congr
    (fun _ hc => ext_eq s u hc)

lemma cont_freq (hs : s ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    Continuous (fun u => H (line s u) c) := by
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (ext_cont hs) 0 1
  exact (h.comp (continuous_id.prodMk continuous_const)).congr (fun u => (ext_eq s u hc).symm)

end Kernel

end Subthree.Marginal.Extreme
