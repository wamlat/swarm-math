import Subthree.RunOrderedStages

/-! A finite graph rectangle construction for every fixed prefix suffices for all measurable selections and all type codes. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {E F Z : Projector R.Row}
open ProbabilityTheory Compare
variable {d : JointSample R}
open Frob.Prefix
variable {D : Series R.rowWeights R.pwr} {V : Paths d.Ω}
variable {C : CountChoice R E} {J : JumpData d E Z}
variable {q k : ℕ} {j : Bool} {M t : ℝ} {B : Set (Fin k → Prefix.Space)}
variable {A : Set (Point (Pair R.Row))}
variable {r : ℕ} {h : q ≤ r} {T : Set (Fin k → Mark r)} {z : Reading}

def CountChoice.HasBatches (C : CountChoice R E) :=
  ∀ {q r k : ℕ} (h : q ≤ r) (T : Set (Fin k → Mark r)), ∃ V : ℕ → C.Selections q k,
    C.Stages h T V ∧ ∀ (j : Bool) (t M : ℝ) (m : ℕ)
      (L : Level R.Row) (S : Set (L.Label × L.Label)) (a : ℕ),
      R.Represents (R.regularScore E) j t M (region L S) (C.selected j t M m (V a))

theorem CountChoice.GraphJumps.approximation (g : C.GraphJumps J)
    (hs : R.ThreePieces E F Z) (hc : C.HasBatches) (j : Bool)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hm : 1 ≤ M) (q : ℕ)
    {A : Set d.X} (ha : A ∈ d.C.sets) (hb : MeasurableSet B) :
    R.Achieves (R.regularScore E) j t M (J.report j t M q (project d.levels ⁻¹' A) B) ∧
      ∀ z, Integrable (J.exactTotal j t M q B z) (pairLaw R.rowWeights) := by
  apply g.report_limit hs j ht hm q hb
  intro m
  apply g.sections j ht hm q m hb
  rintro _ ⟨r,h,T,rfl⟩
  obtain ⟨V,hv,hb'⟩ := hc h T
  change A ∈ sets d.levels at ha
  obtain ⟨⟨l,S⟩,rfl⟩ := ha
  rw [project_region]
  exact g.fixed j t hm m _ hv (hb' j t M m (d.levels l) S)

end Subthree.Run
