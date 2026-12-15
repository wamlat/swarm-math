import Subthree.WitnessRowEntropyUpper

/-! Section 40. Pad a nonnegative test of mass at most two by a constant. This avoids a separate case for small or zero masses. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Growth
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t n : ℝ}

lemma padded (ht : 0 ≤ t) (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) (exp t))
    (hm : ν.mean g ≤ 2) :
    ∃ ρ, Ent.AC ρ ν ∧ Ent.KL ρ ν ≤ t+1 ∧ ∀ f, ν.mean f = 0 →
      ν.mean (fun y => f y * g y) = 2 * ρ.mean f := by
  let F := fun y => g y + (2-ν.mean g)
  have hn := ν.mean_nonneg fun y => (hg y).1
  have hf (y) : 0 ≤ F y := add_nonneg (hg y).1 (sub_nonneg.mpr hm)
  have he : ν.mean F = 2 := by
    rw [show F = (fun y => g y + (2-ν.mean g)) from rfl,Weights.mean_add,Weights.mean_const]
    ring
  obtain ⟨ρ,hρ⟩ := Ent.densityLaw ν hf
  refine ⟨ρ,hρ.ac,?_,?_⟩
  · unfold Ent.KL
    rw [← ρ.mean_const (t+1)]
    apply ρ.mean_except
    intro y hy
    have hm' := hρ.masses y
    rw [he] at hm'
    have hF : F y ≤ 2*exp (t+1) := by
      rw [exp_add]
      unfold F
      linarith only [hn,(hg y).2,Real.one_le_exp_iff.mpr ht,
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (exp_pos t).le]
    rw [sub_le_iff_le_add,← Real.exp_le_exp,exp_log hy,exp_add,exp_log (hρ.ac y hy)]
    linarith only [hm',mul_le_mul_of_nonneg_left hF (ν.nonneg y)]
  intro f hz
  have hh := hρ.test f
  rw [he] at hh
  simp only [F,add_mul,Weights.mean_add,Weights.mean_scale,hz,mul_zero,add_zero] at hh
  simpa only [mul_comm (g _)] using hh


end Growth

end Subthree
