import Subthree.PointConditionalLimit

/-! One increasing sequence gives almost sure convergence for both colours on almost every type pair. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {f g : Space → ℝ}
open Loeb
variable {Λ : Measure Space}
open ProbabilityTheory
variable {ρ : Measure Ξ} {K : Kernel Ξ Ω} [IsMarkovKernel K]
  {Y : Ω → ℝ} {b : Bool → Space → ℝ} {Z : Bool → Ω → ℝ}

theorem Paths.common [IsFiniteMeasure ρ] (D : Paths Ω) (K : Kernel Ξ Ω) [IsMarkovKernel K]
    (C : Cover) (hb : ∀ j, Measurable (b j)) (hz : ∀ j, Measurable (Z j))
    (h : ∀ᵐ x ∂ρ, D.Law (K x) ∧ ∀ j, Represents D (K x) (Z j) (b j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂ρ, ∀ᵐ ω ∂K x, ∀ j,
      Tendsto (fun n => D.center (K x) (φ n) (C.keep (φ n)) (b j) ω)
        atTop (𝓝 (Z j ω)) := by
  let f (n : ℕ) (x : Ξ) := D.sqError K n C (b true) (Z true) x +
    D.sqError K n C (b false) (Z false) x
  have hm (n : ℕ) : Measurable (f n) :=
    (D.sqError_meas K n C (hb true) (hz true)).add (D.sqError_meas K n C (hb false) (hz false))
  have he : ∀ᵐ x ∂ρ, Tendsto (fun n => f n x) atTop (𝓝 0) := by
    filter_upwards [h] with x hx
    have ht := fun j => (hx.2 j).sqError_zero hx.1 C
    simpa only [add_zero] using (ht true).add (ht false)
  obtain ⟨φ,hφ,ht⟩ := fast_subsequence hm he
  refine ⟨φ,hφ,?_⟩
  filter_upwards [h,ht] with x hx hv
  apply ae_all_iff.mpr
  intro j
  have hp := hx.2 j
  have hl n := hp.window_lp hx.1 C (φ n)
  apply Fast.almost _ hl
  refine fast_of_second hl hp.residual ?_
  filter_upwards [hv] with n hn
  exact (D.sqError_add K (φ n) C b Z x j).trans_lt hn

end Subthree.Frob.Prefix
