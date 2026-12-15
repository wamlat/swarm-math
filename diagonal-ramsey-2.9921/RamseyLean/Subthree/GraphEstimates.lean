import Subthree.CutEstimate
import Subthree.Projections
import Subthree.SchurLabels

/-! The graph sequence is common to the two colours. Its actual
overlaps have uniformly vanishing rectangle averages in both
orientations, with no restriction on the varying rectangle. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Ent
open scoped Topology
open Overlaps.Cert (Arm)
variable {s : Setting} {P : Plan s}

open Weighted

namespace Run
variable (R : Run P)

theorem small_rectangles {ε : ℝ} (he : 0 < ε) (j : Bool) :
    ∀ᶠ i : ℕ in atTop,
    let x := R.x i
    (∀ f g : Subtype x.retained → ℝ, (∀ v, |f v| ≤ 1) → (∀ v, |g v| ≤ 1) →
      |x.law.avg (fun v w => f v * x.X j v w * g w)| < ε) ∧
    (∀ f g : x.V → ℝ, (∀ y, |f y| ≤ 1) → (∀ y, |g y| ≤ 1) →
      |(x.columnLaw j).avg (fun y z => f y * x.dualX j y z * g z)| < ε) := by
  have hlim := R.real_grows.const_div_atTop (cost (s.price j) R.δ R.c)
  filter_upwards [R.inputs,hlim.eventually (gt_mem_nhds he)] with i hi ht
  have ha := Input.budget (hi j)
  obtain ⟨hr,hc⟩ := Input.control (hi j)
  exact ⟨fun _ _ hf hg => (hr.rectangle (R.x i).npos ha hf hg).trans_lt ht,
    fun _ _ hf hg => (hc.rectangle (R.x i).npos ha hf hg).trans_lt ht⟩

theorem mean_zero (j : Bool) :
    Tendsto (fun i => (R.x i).law.avg ((R.x i).X j)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (R.real_grows.const_div_atTop (cost (s.price j) R.δ R.c))
  · filter_upwards [R.inputs] with i hi using
      ((Input.control (hi j)).1.total (R.x i).npos (Input.budget (hi j))).1
  filter_upwards [R.inputs] with i hi using
    ((Input.control (hi j)).1.total (R.x i).npos (Input.budget (hi j))).2

end Run
end Subthree
