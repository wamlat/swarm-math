import Subthree.LoebCodes

/-! The pushforward of the pair law supplies a trajectory for every nested sequence of levels. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] (μ : ∀ i, Weights (W i))

def typesLaw (p : ℕ → Level W) := (pairLaw μ).map (project p)

instance types_prob (p : ℕ → Level W) : IsProbabilityMeasure (typesLaw μ p) :=
  ⟨by rw [typesLaw,Measure.map_apply (project_meas _) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

def path (hp : Monotone p) : Trajectory μ p (typesLaw μ p) where
  nested := hp
  left n x := (read p n x).1
  right n x := (read p n x).2
  read_meas n V := read_meas (p := p) (n := n) fun w => V w.1 w.2
  law n V := by
    have h := read_meas (p := p) (n := n) fun w => V w.1 w.2
    exact (integral_map (project_meas p).aemeasurable h.aestronglyMeasurable).trans
      (observe_integral μ (p n) V)
  follows m n t ht := Eventually.of_forall fun x => by
    have h : Prod.map t t (read p n x) = read p m x := observe_follows ht x.sample
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

lemma path_atom (hp : Monotone p) (a b : (p n).Label) :
    (path μ hp).atom n a b = read p n ⁻¹' {(a,b)} := by
  ext x
  change ((read p n x).1 = a ∧ (read p n x).2 = b) ↔ read p n x = (a,b)
  rw [Prod.ext_iff]

end Subthree.Frob.Loeb
