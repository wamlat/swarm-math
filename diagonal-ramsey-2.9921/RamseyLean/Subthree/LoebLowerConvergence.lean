import Subthree.LoebLowerLimit

/-! Apply the approximation lemma to convergence in measure of both coordinates along any nontrivial filter. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory Compare
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {f g : ℝ → ℝ≥0∞} {X Y : Ω → ℝ} {d : ℝ}
open Set
variable {S T : Set ℝ}
variable {X' Y' : Ω → ℝ} {ε δ a b : ℝ}

theorem approx_of_tendsto [IsFiniteMeasure ν] {ι : Type} {l : Filter ι} [l.NeBot]
    {V W : ι → Ω → ℝ} (hx : TendstoInMeasure ν V l X) (hy : TendstoInMeasure ν W l Y)
    (h : ∀ᶠ i in l, Lower ν (V i) (W i)) : ApproxLower ν X Y := by
  intro δ hd
  have ht := (tendstoInMeasure_iff_measureReal_dist.mp hx δ hd).add
    (tendstoInMeasure_iff_measureReal_dist.mp hy δ hd)
  rw [add_zero] at ht
  obtain ⟨i,hi,hi'⟩ := (h.and (ht.eventually (gt_mem_nhds hd))).exists
  refine ⟨V i,W i,{ω | δ ≤ dist (V i ω) (X ω)} ∪ {ω | δ ≤ dist (W i ω) (Y ω)},
    hi,(measureReal_union_le _ _).trans hi'.le,?_⟩
  intro ω hω
  rw [← Real.dist_eq,← Real.dist_eq,dist_comm (X ω),dist_comm (Y ω)]
  exact ⟨(not_le.mp fun hh => hω (.inl hh)).le,(not_le.mp fun hh => hω (.inr hh)).le⟩

theorem Lower.sub_const (h : Lower ν X Y) (a b : ℝ) :
    Lower ν (fun ω => X ω - a) (fun ω => Y ω - b) := by
  intro x y
  simp only [sub_le_iff_le_add]
  exact h (x+a) (y+b)

end Subthree.Frob.Loeb
