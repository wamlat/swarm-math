import Subthree.PointExhaustion

/-! Growth and measurability of the mark lists are uniform over the choice of cutoff subsequence. -/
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

lemma Paths.lists_grow (D : Paths Ω) (C : Cover) {φ : ℕ → ℕ} (hφ : Monotone φ)
    (k r s : ℕ) (h : r ≤ s) (ω : Ω) :
    ∃ l, (D.lists C φ k s ω).Perm (D.lists C φ k r ω ++ l) :=
  D.growth (hφ h) (C.mono (hφ h)) k ω

lemma Paths.tallies (D : Paths Ω) (C : Cover) (φ : ℕ → ℕ) (k r : ℕ)
    (h : Fin k → Space → ℝ) (hh : ∀ i, Measurable (h i)) :
    Measurable (Ramsey.Tally (D.lists C φ k r) (Ramsey.productTest h)) :=
  D.tally_meas _ (C.measurable (φ r))
    (Finset.measurable_prod (f := fun i (y : Fin k → Space) => h i (y i)) univ
      (fun i _ => (hh i).comp (measurable_pi_apply i))).ennreal_ofReal

lemma Paths.Law.series_counts (hp : D.Law P) (C : Cover) (φ : ℕ → ℕ) (n : ℕ) :
    Poisson.Counts P (fun k => D.lists C φ k n) (hp.series C φ n).intensity :=
  hp.counts _ (C.measurable (φ n))

lemma Paths.joint_list (D : Paths Ω) (C : Cover) (φ : ℕ → ℕ) (k n : ℕ) (P : Measure Ω) :
    Ramsey.Attached P (D.lists C φ k n)
      (D.joint (φ n) (C.keep (φ n)) k P) :=
  D.attached _ (C.measurable (φ n)) _ _

end Subthree.Frob.Prefix
