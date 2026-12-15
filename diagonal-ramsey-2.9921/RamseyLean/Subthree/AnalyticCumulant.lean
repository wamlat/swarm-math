import Subthree.CumulantLog
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The infinite cumulant is analytic in the open vertical strip.
On each small rectangle the norm bound is summable uniformly. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel


def stripSet : Set ℂ := {z | z.re ∈ Ioo (0:ℝ) 1}

lemma open_strip : IsOpen stripSet := isOpen_Ioo.preimage Complex.continuous_re
lemma in_strip {z : ℂ} (hz : z ∈ stripSet) : z.re ∈ Ico (0:ℝ) 1 :=
  ⟨hz.1.le,hz.2⟩

lemma H_diff {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    DifferentiableOn ℂ (fun z => H z c) stripSet := by
  by_cases hn : c = 0
  · simp_rw [hn,H_zero]
    fun_prop
  apply DifferentiableOn.congr (f := fun z : ℂ =>
    (-Complex.log (1-c*z)-c*z)/(c:ℂ)^2) _ (fun _ hz => H_log (in_strip hz) hc hn)
  intro z hz
  have he : 1-(c:ℂ)*z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (den_pos (in_strip hz) hc))
  have hd := ((differentiableAt_id (𝕜 := ℂ) (x := z)).const_mul (c:ℂ))
  exact ((((hd.const_sub _).clog he).neg.sub hd).div_const _).differentiableWithinAt

variable {ν : Measure ℝ} (d : Spectrum ν)

def part (n : ℕ) (z : ℂ) := (amount d n:ℂ) * H z (d.c n)
def cumulant (z : ℂ) := (d.g:ℂ)*(z^2/2) + ∑' n, part d n z

lemma part_sum (hc : ∀ n, d.c n ≤ 1) {z : ℂ} (hz : z.re ∈ Ico (0:ℝ) 1) :
    Summable (fun n => part d n z) := by
  apply Summable.of_norm_bounded ((masses d).summable.mul_right (‖z‖^2/(1-z.re)))
  intro i
  rw [part,norm_mul,Complex.norm_real,Real.norm_of_nonneg (amount_nn _ _)]
  exact mul_le_mul_of_nonneg_left (H_norm hz ⟨d.hc _,hc _⟩) (amount_nn _ _)

lemma series_diff (hc : ∀ n, d.c n ≤ 1) {z : ℂ} (hz : z ∈ stripSet) :
    DifferentiableAt ℂ (fun w => ∑' n, part d n w) z := by
  obtain ⟨a,ha,ha'⟩ := exists_between hz.2
  let U : Set ℂ := {w | ‖w‖ < ‖z‖+1} ∩ {w | w.re ∈ Ioo (0:ℝ) a}
  have ho : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_Ioo.preimage Complex.continuous_re)
  have hs : U ⊆ stripSet := fun _ h => ⟨h.2.1,h.2.2.trans ha'⟩
  have hU : U ∈ 𝓝 z := ho.mem_nhds ⟨by simp, hz.1,ha⟩
  refine DifferentiableOn.differentiableAt (Complex.differentiableOn_tsum_of_summable_norm
    (F := part d) ((masses d).summable.mul_right ((‖z‖+1)^2/(1-a))) ?_ ho ?_) hU
  · intro i
    exact (H_diff ⟨d.hc i,hc i⟩).const_mul _ |>.mono hs
  intro i w hw
  rw [part,norm_mul,Complex.norm_real,Real.norm_of_nonneg (amount_nn _ _)]
  apply mul_le_mul_of_nonneg_left _ (amount_nn d i)
  apply (H_norm (in_strip (hs hw)) ⟨d.hc i,hc i⟩).trans
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg w) hw.1.le 2)
    (sub_pos.mpr ha') (sub_le_sub_left hw.2.2.le _)

theorem analytic_cumulant (hc : ∀ n, d.c n ≤ 1) :
    AnalyticOnNhd ℂ (fun z => Complex.exp (cumulant d z)) stripSet := by
  apply DifferentiableOn.analyticOnNhd _ open_strip
  intro z hz
  have hg : DifferentiableAt ℂ (fun w : ℂ => (d.g:ℂ)*(w^2/2)) z := by fun_prop
  exact (hg.add (series_diff d hc hz)).cexp.differentiableWithinAt

end Kernel

end Subthree.Marginal.Extreme
