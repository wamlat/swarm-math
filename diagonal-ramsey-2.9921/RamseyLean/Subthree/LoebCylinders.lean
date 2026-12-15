import Subthree.LoebNonnegative

/-! Pulling back a finite type event gives exactly the internal event cut out by graph labels. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}

def region (P : Level W) (S : Set (P.Label × P.Label)) : Event (Pair W) :=
  fun i => (links P).tag i ⁻¹' S

lemma project_region (S : Set (Labels p n)) :
    project p ⁻¹' (read p n ⁻¹' S) = lift (region (p n) S) :=
  label_set (links (p n)).tag S

lemma region_meas (S : Set (Labels p n)) : MeasurableSet (read p n ⁻¹' S) :=
  MeasurableSpace.measurableSet_generateFrom (cylinder S)

variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] (μ : ∀ i, Weights (W i))

lemma region_mass (S : Set (Labels p n)) :
    ENNReal.ofReal (prob (draws μ) (region (p n) S)) =
      typesLaw μ p (read p n ⁻¹' S) := by
  rw [typesLaw,Measure.map_apply (project_meas _) (region_meas S),project_region]
  exact (law_lift _ _).symm

lemma region_converges (S : Set (Labels p n)) {F : ∀ i, Pair W i → ℝ}
    {g : Point (Pair W) → ℝ} (ht : Converges (draws μ) F g) (hb : Square (draws μ) F) :
    Tendsto (fun i => (draws μ i).mean (masked (region (p n) S) F i)) U
      (𝓝 (∫ x in project p ⁻¹' (read p n ⁻¹' S), g x ∂pairLaw μ)) := by
  rw [project_region]
  exact ht.on_event hb _

end Subthree.Frob.Loeb
