import Subthree.LoebProductTests

/-! Dominated convergence of products of approximations to the probability of the closed box. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
variable {a b x y t : ℝ} {m n : ℕ}
variable [Fintype J] [Fintype K] {P : J → ExpSum} {R : K → ExpSum}

theorem limit_event [IsFiniteMeasure ν] {V : ℕ → Ω → ℝ} {S : Set Ω}
    (hs : MeasurableSet S) (hv : ∀ n, Measurable (V n))
    (hb : ∀ n ω, V n ω ∈ Set.Icc (0:ℝ) 1)
    (hl : ∀ ω, Tendsto (fun n => V n ω) atTop (𝓝 (S.indicator 1 ω))) :
    Tendsto (fun n => ∫ ω, V n ω ∂ν) atTop (𝓝 (ν.real S)) := by
  have he : (∫ ω, S.indicator (1 : Ω → ℝ) ω ∂ν) = ν.real S := by
    rw [integral_indicator hs]
    simp
  rw [← he]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (hv n).aestronglyMeasurable) (integrable_const _)
    _ (Eventually.of_forall hl)
  exact fun n => Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb n ω).1]
    exact (hb n ω).2

theorem cutoff_integral [IsFiniteMeasure ν] (hm : ∀ i, Measurable (H i)) (a : J → ℝ) :
    Tendsto (fun n => ∫ ω, boxTest (cuts a n) H ω ∂ν) atTop (𝓝 (ν.real (slabs H a))) :=
  limit_event (slabs_meas hm a) (fun n => boxTest_meas (cuts a n) hm)
    (fun n => boxTest_range (P := cuts a n) (fun i => cutoff_good (a i) n) H)
    (cutoff_prod a H)

end Subthree.Frob.Loeb
