import Subthree.PointCommon

/-! Increase both the prefix length and the bound on the two jumps. -/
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
open ProbabilityTheory
variable {ρ : Measure Ξ} {K : Kernel Ξ Ω} [IsMarkovKernel K]
  {Y : Ω → ℝ} {b : Bool → Space → ℝ} {Z : Bool → Ω → ℝ}

def limited (b : Bool → Space → ℝ) (n : ℕ) : Set Space :=
  {y | ∀ j, b j y ≤ n}

def boundedCover (hb : ∀ j, Measurable (b j)) : Cover where
  keep := limited b
  measurable n := by
    simp only [limited,Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hb j) measurable_const
  mono := fun _ _ hn _ hy j => (hy j).trans (Nat.cast_le.mpr hn)
  captures y := eventually_all.mpr fun j => by
    filter_upwards [eventually_ge_atTop ⌈b j y⌉₊] with n hn
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)

lemma boundedCover_bound (hb : ∀ j, Measurable (b j)) (n : ℕ) (j : Bool) :
    ∃ c, ∀ y ∈ (boundedCover hb).keep n, b j y ≤ c :=
  ⟨(n:ℝ),fun _ hy => hy j⟩

abbrev capped (a : Ramsey.Model Ω Space) := boundedCover a.jumpMeas

lemma Paths.Law.capped_local (hp : D.Law P) (a : Ramsey.Model Ω Space)
    (hn : ∀ j y, 0 ≤ a.jump j y) (n : ℕ) :
    Poisson.Local (hp.window n ((capped a).measurable n)) a :=
  hp.local_window n _ a hn (boundedCover_bound a.jumpMeas n)

lemma Paths.Law.capped_error (hp : D.Law P) (a : Ramsey.Model Ω Space)
    (n : ℕ) (j : Bool) (ω : Ω) :
    Poisson.error (hp.window n ((capped a).measurable n)) a j ω =
      a.residual j ω - D.center P n ((capped a).keep n) (a.jump j) ω := by
  unfold Poisson.error Paths.center Paths.Law.window
  simp only [D.points_total]

end Subthree.Frob.Prefix
