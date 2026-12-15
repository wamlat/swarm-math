import Subthree.LoebBlockLimit

/-! For approximation in probability in the plane, a single exceptional set controls both components. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}

open Compare
variable {V : ℕ → Ω → Plane} {Q : Ω → Plane}

theorem lower_of_pairs [IsFiniteMeasure ν] (h : TendstoInMeasure ν V atTop Q)
    (hl : ∀ n, Lower ν (fun ω => (V n ω).1) (fun ω => (V n ω).2)) :
    ApproxLower ν (fun ω => (Q ω).1) (fun ω => (Q ω).2) := by
  intro δ hd
  obtain ⟨n,hn⟩ := ((tendstoInMeasure_iff_measureReal_dist.mp h δ hd).eventually
    (gt_mem_nhds hd)).exists
  refine ⟨_,_,{ω | δ ≤ dist (V n ω) (Q ω)},hl n,hn.le,?_⟩
  intro ω hw
  have ht := lt_of_not_ge (show ¬δ ≤ dist (V n ω) (Q ω) from hw)
  rw [dist_comm,Prod.dist_eq,Real.dist_eq,Real.dist_eq] at ht
  exact max_le_iff.mp ht.le

theorem indep_fixed_limit [IsProbabilityMeasure ν] {G : Ω → Plane} (hg : Measurable G)
    (hq : Measurable Q) (hv : ∀ n, Measurable (V n)) (ht : TendstoInMeasure ν V atTop Q)
    (hi : ∀ n, IndepFun G (V n) ν) : IndepFun G Q ν := by
  have hc : TendstoInMeasure ν (fun _ : ℕ => G) atTop G :=
    tendstoInMeasure_of_tendsto_ae (fun _ => hg.aestronglyMeasurable)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  exact indep_limit hg hq (fun _ => hg) hv hc ht hi

end Subthree.Frob.Loeb
