import Subthree.WitnessParts

/-! Column bounds uniform in the pivot multiplier, and the two-sided central set of columns. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


def scale (R : Run P) (l : Bool) := Ent.scale (s.price l) R.δ R.c

def level (l : Bool) (n : ℕ) :=
  Ent.logBound (s.price l) R.δ (R.chosenRate d.ξ d.exponent n)

lemma level_degree (l : Bool) : Degree (d.level l) (1/2) :=
  (R.chosenRate_degree _ _).logBound (by norm_num) _ _

lemma caps (l : Bool) : ∀ᶠ i in U,
    ∀ f : R.Row i → ℝ, (∀ v, f v ∈ Set.Icc (0:ℝ) 1) →
      Bulk.Cap (R.columnWeights l i) (Bulk.part (d.ρ i) (R.bias d.j d.t l i) f)
        (R.pwr i) (scale R l) (d.level l (R.pwr i)) := by
  filter_upwards [d.ready,R.matrix_input l] with i hi hp f hf
  obtain ⟨w,hw,hx⟩ := d.bias_ratio i l
  exact Bulk.part_cap hp.tests hi.restricted.2 (R.pwr_pos i) hf hw hx

lemma base_cap (l : Bool) : ∀ᶠ i in U,
    Bulk.Cap (R.columnWeights l i) (d.base i l) (R.pwr i) (scale R l)
      (d.level l (R.pwr i)) := by
  filter_upwards [d.caps l] with i hi
  have he : d.base i l = Bulk.part (d.ρ i) (R.bias d.j d.t l i) (fun _ => 1) := by
    funext y
    simp only [Bulk.part,one_mul,base,Features.expect]
  rw [he]
  exact hi _ (by simp)

def Core (i : ℕ) (l : Bool) (y : R.Col i) := |d.base i l y| ≤ eps (R.pwr i)^4

def Supported (i : ℕ) (l : Bool) (g : R.Col i → ℝ) := ∀ y, 0 < g y → d.Core i l y


end DeletionWitness

end Subthree.Run
