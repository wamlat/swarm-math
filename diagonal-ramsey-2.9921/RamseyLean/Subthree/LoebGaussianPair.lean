import Subthree.LoebNormalAssociation

/-! Specialize the linear combination and association criteria to two selected coordinates. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory Compare
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {f g : ℝ → ℝ≥0∞} {X Y : Ω → ℝ} {d : ℝ}

variable {J : Type} {H : J → Ω → ℝ}

theorem normal_pair (h : JointNormal ν H) (i j : J) : NormalPair ν (H i) (H j) := by
  intro a b
  let c (k : Bool) := if k then a else b
  let s (k : Bool) := if k then i else j
  have he : linear c s H = fun ω => a * H i ω + b * H j ω := by
    funext ω
    rw [linear,Fintype.sum_bool]
    rfl
  unfold Normal
  rw [← he]
  exact h Bool c s

lemma MomentLaw.entry_lp (h : MomentLaw ν H) (i : J) : MemLp (H i) 2 ν := by
  apply (memLp_two_iff_integrable_sq (h.entry_int i).aestronglyMeasurable).mpr
  have he : monomial H (fun _ : Bool => i) = fun ω => H i ω ^ 2 := by
    funext ω
    rw [monomial,Fintype.prod_bool,sq]
  rw [← he]
  exact h.integrable _

theorem GaussianMoments.associated [IsProbabilityMeasure ν] (h : GaussianMoments ν H)
    (i j : J) (hi : Measurable (H i)) (hj : Measurable (H j))
    (hc : 0 ≤ ∫ ω, H i ω * H j ω ∂ν) :
    Compare.Associated (ν.map fun ω => (H i ω,H j ω)) :=
  (normal_pair h.normal i j).associated hi hj (h.entry_lp i) (h.entry_lp j) hc

end Subthree.Frob.Loeb
