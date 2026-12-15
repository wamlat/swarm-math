import Subthree.CumulantLine

/-! Integrate cumulants against a variance measure. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel


def K (a : Action) (s u : ℝ) : ℂ :=
  (a (fun c => (H (line s u) c).re) : ℂ) +
  (a (fun c => (H (line s u) c).im) : ℂ) * Complex.I

def B (s : ℝ) := (base s)^2/(1-base s)

variable {r : Range} {a : Action} {s : ℝ} {n : ℕ}

lemma limit_range (hr : r.C ≤ 1) : Set.Icc 0 r.C ⊆ Set.Icc (0:ℝ) 1 :=
  Icc_subset_Icc le_rfl hr

lemma K_cap (hs : s ∈ Ico (0:ℝ) 1) (hr : r.C ≤ 1) (ha : Controlled r a) (u : ℝ) :
    (K a s u).re ≤ r.W * B s := by
  simp only [K,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
  apply ha.upper _ _ (div_nonneg (sq_nonneg _) (sub_nonneg.mpr (base_range hs).2.le))
  intro c hc
  simpa only [line_re,B] using H_real (strip hs u) (limit_range hr hc)

lemma K_freq (hs : s ∈ Ico (0:ℝ) 1) (hr : r.C ≤ 1) (ha : Controlled r a) :
    Continuous (K a s) := by
  have he := ha.varies (fun u c => (H (line s u) c).re) (fun _ hc =>
    Complex.continuous_re.comp (cont_freq hs (limit_range hr hc)))
  have hi := ha.varies (fun u c => (H (line s u) c).im) (fun _ hc =>
    Complex.continuous_im.comp (cont_freq hs (limit_range hr hc)))
  exact (Complex.continuous_ofReal.comp he).add
    ((Complex.continuous_ofReal.comp hi).mul continuous_const)

lemma K_limit {f : ℕ → Action} (hs : s ∈ Ico (0:ℝ) 1) (hr : r.C ≤ 1)
    (ha : Converges r f a) (u : ℝ) :
    Tendsto (fun n => K (f n) s u) atTop (𝓝 (K a s u)) := by
  have h := (cont_scale hs u).mono (limit_range hr)
  have e := ha _ (Complex.continuous_re.comp_continuousOn h)
  have i := ha _ (Complex.continuous_im.comp_continuousOn h)
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp e).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp i).mul_const _)

lemma act_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 r.C)) :
    ContinuousOn (fun p => act p f) (allowed r n) := by
  refine continuousOn_finsetSum _ (fun i _ => ContinuousOn.mul (by fun_prop) ?_)
  exact hf.comp (by fun_prop : ContinuousOn (fun p : ArrayV n => p.2 i) (allowed r n))
    (fun _ hp => hp.2.1 i)

lemma K_cont (hs : s ∈ Ico (0:ℝ) 1) (hr : r.C ≤ 1) (u : ℝ) :
    ContinuousOn (fun p => K (act p) s u) (allowed r n) := by
  have h := (cont_scale hs u).mono (limit_range hr)
  have e := act_cont (n := n) (Complex.continuous_re.comp_continuousOn h)
  have i := act_cont (n := n) (Complex.continuous_im.comp_continuousOn h)
  exact (Complex.continuous_ofReal.comp_continuousOn e).add
    ((Complex.continuous_ofReal.comp_continuousOn i).mul continuousOn_const)

end Kernel

end Subthree.Marginal.Extreme
