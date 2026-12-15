import Subthree.PointCover

/-! Every exhausting sequence of mark windows recovers the represented residual in mean square. -/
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

theorem Represents.window_limit (hr : Represents D P Y f) (hp : D.Law P) (C : Cover) :
    Tendsto (fun n => eLpNorm (D.center P n (C.keep n) f - Y) 2 P) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (C.tends D P hr.meas hr.lp) (fun _ => bot_le)
  intro n
  dsimp only
  rw [D.center_eq P n (C.measurable n)]
  exact hr.estimate hp (hp.supported n (C.measurable n) hr.meas hr.lp)

theorem Represents.in_measure (hr : Represents D P Y f) (hp : D.Law P) (C : Cover) :
    TendstoInMeasure P (fun n => D.center P n (C.keep n) f) atTop Y :=
  tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0) (hr.window_limit hp C)

theorem Represents.window_lp (hr : Represents D P Y f) (hp : D.Law P) (C : Cover) (n : ℕ) :
    MemLp (D.center P n (C.keep n) f) 2 P := by
  rw [D.center_eq P n (C.measurable n)]
  exact (hp.compensate_iso (hp.supported n (C.measurable n) hr.meas hr.lp)).1

end Subthree.Frob.Prefix
