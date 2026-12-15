import Subthree.SamplingRescale

/-! The regularity test controls one centered increment against every product of bounded row and column multipliers. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def increment (i : ℕ) (l : Bool) := Sampling.term (d.w i) (d.H i l)

def budget (R : Run P) (i : ℕ) := (eps (R.pwr i)^6)⁻¹

lemma nearby {τ : Weights (R.Row i)} (hd : Ent.Density τ (d.ρ i) (budget R i)) :
    d.Nearby i τ := by
  have h := Averaging.density_support hd
  exact ⟨h,Weighted.Pivot.relative hd h⟩

lemma tests (l : Bool) : ∀ᶠ i in U, Sampling.Tests (d.σ i) (R.columnWeights l i)
    ((R.x i).entries l) (d.ρ i) (d.increment i l) (budget R i) (d.error l (R.pwr i)) := by
  filter_upwards [d.replace_one l] with i hi f g hf hg
  have hs : Stable (d.ρ i) (budget R i) (d.test i l f g) (d.error l (R.pwr i)) :=
    fun _ h => hi _ (d.nearby h) _ _ hf hg
  have he (v : R.Row i) :
      Sampling.value (d.σ i) (R.columnWeights l i) (Sampling.weight ((R.x i).entries l) f g)
        (d.increment i l v) =
      d.test i l f g v - Sampling.value (d.σ i) (R.columnWeights l i)
        (Sampling.weight ((R.x i).entries l) f g) (fun _ _ => 1) := by
    rw [increment,value_shift,test,Features.probe_eq]
  simp_rw [he]
  exact hs.offset _


end DeletionWitness

end Subthree.Run
