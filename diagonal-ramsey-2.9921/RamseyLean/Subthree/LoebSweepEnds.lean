import Subthree.LoebSweep

/-! At zero the two blocks are sampled independently. At one both blocks use the same observation. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {H : J → Ω → ℝ}
  {P : J → ExpSum} {t z : J → ℝ} {s : Finset J}
variable {K : Type} [Fintype K] {G : K → Ω → ℝ} {u : ℝ}

variable [IsProbabilityMeasure ν] (P : J → ExpSum) (R : K → ExpSum)

theorem sweep_zero (H : J → Ω → ℝ) (G : K → Ω → ℝ) :
    (∫ ω, boxTest (Sum.elim P R) (sweep H G 0) ω ∂ν.prod ν) =
      (∫ ω, boxTest P H ω ∂ν) * ∫ ω, boxTest R G ω ∂ν := by
  have he (ω : Ω × Ω) : boxTest (Sum.elim P R) (sweep H G 0) ω =
      boxTest P H ω.1 * boxTest R G ω.2 := by
    rw [sweep,test_sum]
    simp [boxTest]
  simp_rw [he]
  exact integral_prod_mul _ _

theorem sweep_one (H : J → Ω → ℝ) (G : K → Ω → ℝ) :
    (∫ ω, boxTest (Sum.elim P R) (sweep H G 1) ω ∂ν.prod ν) =
      ∫ ω, boxTest P H ω * boxTest R G ω ∂ν := by
  have he (ω : Ω × Ω) : boxTest (Sum.elim P R) (sweep H G 1) ω =
      boxTest P H ω.1 * boxTest R G ω.1 := by
    rw [sweep,test_sum]
    simp [boxTest]
  simp_rw [he]
  rw [integral_fun_fst (fun ω => boxTest P H ω * boxTest R G ω),probReal_univ,one_smul]

theorem correlation_of_sweep
    (hs : ∀ {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
      {A B : Type} [Fintype A] [Fintype B] {X : A → Ω → ℝ} {Y : B → Ω → ℝ},
      Family ν (Sum.elim X Y) → ∃ d, Interpolates (ν.prod ν) (sweep X Y) d) :
    ExpCorrelation := by
  intro Ω _ ν _ A B _ _ X Y hh P R hp hr
  obtain ⟨d,hd⟩ := hs hh
  rw [← sweep_zero,← sweep_one]
  exact hd.increases (P := Sum.elim P R) (Sum.rec hp hr)

end Subthree.Frob.Loeb
