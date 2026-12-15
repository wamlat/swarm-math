import Subthree.PointLpLimit

/-! The same mark function represents the limit on every fibre where the compensated approximations are fast. -/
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
variable [IsProbabilityMeasure P]
variable {Y : Ω → ℝ} {a : ℕ → ℕ} {u : ℕ → Space → ℝ}

structure Represents (D : Paths Ω) (P : Measure Ω) (Y : Ω → ℝ) (f : Space → ℝ) : Prop where
  meas : Measurable f
  lp : MemLp f 2 (D.intensity P)
  residual : MemLp Y 2 P
  approx : ∃ (a : ℕ → ℕ) (u : ℕ → Space → ℝ),
    (∀ n, Supported (D.intensity P) (a n) (u n)) ∧
    Tendsto (fun n => eLpNorm (u n - f) 2 (D.intensity P)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (D.compensate P (a n) (u n) - Y) 2 P) atTop (𝓝 0)

theorem Paths.Law.representation (hp : D.Law P)
    (hu : ∀ n, Supported (D.intensity P) (a n) (u n))
    (hy : MemLp Y 2 P) (he : Fast P (fun n => D.compensate P (a n) (u n)) Y) :
    Represents D P Y (finalValue u) ∧
    ∀ᵐ y ∂D.intensity P, Tendsto (fun n => u n y) atTop (𝓝 (finalValue u y)) := by
  obtain ⟨t,ht⟩ := he.cauchy
  simp only [hp.distance (hu _) (hu _)] at ht
  have hl := fun n => (hu n).lp
  obtain ⟨ha,hf⟩ := speed_limit hl t ht
  exact ⟨⟨finalValue_meas (fun n => (hu n).meas),lp_limit hl hf,hy,a,u,hu,hf,he.tendsto⟩,ha⟩

end Subthree.Frob.Prefix
