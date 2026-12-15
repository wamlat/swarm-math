import Subthree.BiasDomination

/-! Apply dominated convergence separately to each finite product. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Tensor.Rooted
variable {H : J → Ω → ℝ} [DecidableEq A]
variable {σ : J → Bool} {c : Bool → B → ℝ} {j : B → J}
variable {Ω' : Type} [MeasurableSpace Ω'] {μ : Measure Ω'}
  {F : ℕ → J → Ω' → ℝ}
variable {F : ℕ → J → Ω → ℝ} {V : J → Ω → ℝ}

theorem Dominated.limit [IsFiniteMeasure ν] (h : Dominated ν F H) :
    MomentLimit ν F ν H := by
  choose V hv hb using h.majorant
  have he (j : J) : ∀ᵐ ω ∂ν, |H j ω| ≤ V j ω := by
    filter_upwards [h.point j,ae_all_iff.mpr (hb j)] with ω ht hw
    exact le_of_tendsto ht.abs (Eventually.of_forall hw)
  constructor
  · intro A _ s
    exact (Powers.monomial_int hv s).mono' (mono_meas h.target s).aestronglyMeasurable
      (mono_bound he s)
  intro A _ s
  exact tendsto_integral_of_dominated_convergence (monomial V s)
    (fun i => (mono_meas (h.meas i) s).aestronglyMeasurable) (Powers.monomial_int hv s)
    (fun i => mono_bound (fun j => hb j i) s) (h.mono_point s)

theorem Dominated.join {F' : ℕ → K → Ω → ℝ} {H' : K → Ω → ℝ}
    (h : Dominated ν F H) (h' : Dominated ν F' H') :
    Dominated ν (fun i => Sum.elim (F i) (F' i)) (Sum.elim H H') where
  meas i := Sum.rec (h.meas i) (h'.meas i)
  target := Sum.rec h.target h'.target
  majorant := Sum.rec h.majorant h'.majorant
  point := Sum.rec h.point h'.point

end Subthree.Frob.Loeb.Bias
