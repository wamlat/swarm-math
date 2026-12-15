import Subthree.BiasRegular

/-! Pass independence through convergence in probability for each finite projection of the counts. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Poisson
variable {H : J → Ω → ℝ} {D : K → Ω → ℕ} {s : A → J}
  {S : Finset K} {c : ↥S → ℝ} {d : A → ℝ}
open Compare
variable {G Q : Bool → Ω → ℝ} {U : Bool → SquareBlock J}
variable [IsProbabilityMeasure ν] {V : ℕ → Bool → SquareBlock J}

theorem indep_array_limit {L : ℕ → Ω → Plane} {X : Ω → Plane}
    (hx : Measurable X) (hy : Measurable (state D))
    (hl : ∀ n, Measurable (L n)) (ht : TendstoInMeasure ν L atTop X)
    (h : ∀ n, IndepFun (L n) (state D) ν) : IndepFun X (state D) ν := by
  apply indep_project hy
  intro S
  have hm := (Poisson.project_meas S).comp hy
  have hc : TendstoInMeasure ν (fun _ : ℕ => Poisson.project S ∘ state D)
      atTop (Poisson.project S ∘ state D) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => hm.aestronglyMeasurable)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  exact indep_limit hx hm hl (fun _ => hm) ht hc
    (fun n => (h n).comp measurable_id (Poisson.project_meas S))

theorem Separate.regular (h : Separate ν D (Sum.elim G H))
    (hd : FactorialLaw ν D) (hg : Family ν (Sum.elim G H))
    (hm : ∀ j, Measurable (Q j)) (hq : ∀ j, MemLp (Q j) 2 ν)
    (ht : ∀ j, Tendsto (fun n => second ν ((V n j).estimate H - Q j)) atTop (𝓝 0)) :
    IndepFun (coords (G + Q)) (state D) ν := by
  have hx (j : Bool) : Measurable ((G+Q) j) := (hg.meas (.inl j)).add (hm j)
  exact indep_array_limit ((hx true).prodMk (hx false)) hd.state_meas
    (fun n => approx_meas hg (V n)) (approx_tendsto hg hq ht) (fun n => h.squares _)

end Subthree.Frob.Loeb.Bias
