import Subthree.RunMaskedTiny

/-! A conditional estimate on row laws with logarithmically bounded density suffices above the small rectangle threshold. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}
variable {T : R.Scores} {b c d M : ℝ}
  {A : R.Factor true} {B : R.Factor false}
  {v : ∀ i, R.Tuple k i} {K : R.Scores}
  {σ : ∀ i, Weights (R.Tuple k i)} {D t : ℝ}
open Averaging
variable {H : ∀ k i, R.Tuple k i → Prop}

variable {q : Option Bool} {m : Ramsey.Mode} {G : Bool → R.Scores}

open Approximation
variable {L : Filter ℕ}

variable {i : ℕ} {F ε a : ℝ}

variable {Y : R.Keeps i} {Q : Ramsey.Box (R.graph G i)}


def SmallDeletion (R : Run P) (i : ℕ) (Y : R.Keeps i) (M : ℝ) :=
  ∀ j, ES.mass (R.columnWeights j i) (Y j)ᶜ * R.pwr i ≤ M

def DeletionTest (R : Run P) (j : Bool) (t F D : ℝ) (k i : ℕ) (Y : R.Keeps i) (ε : ℝ) :=
  ∀ σ ρ : Weights (R.Row i),
    Ent.Density σ (R.rowWeights i) ((k+2:ℕ) * log (R.pwr i)) →
    Ent.Density ρ (R.rowWeights i) ((k+2:ℕ) * log (R.pwr i)) →
    σ.mean (fun u => ρ.mean (R.corrected j t F i Y u)) ≤ D / F + ε

def DeletionPrice (R : Run P) (j : Bool) (t F D : ℝ) :=
  ∀ (k : ℕ) (M ε : ℝ), 0 < ε → ∀ᶠ i in U, ∀ Y : R.Keeps i,
    R.SmallDeletion i Y M → R.DeletionTest j t F D k i Y ε

theorem DeletionTest.local_bound (h : R.DeletionTest j t F D k i Y ε)
    (hs : Q.score = (R.graph G i).value (.deleted j t) (R.kept G i Y))
    (hq : R.threshold k i ≤ Q.mass) :
    Q.avg (fun u v => Q.pivot j F u v - Q.score u v) / Q.mass ≤ D / F + ε := by
  have hp := (R.threshold_pos k i).trans_le hq
  rw [masked_mass] at hq
  obtain ⟨h₁,h₂⟩ := density_pair hq (R.threshold_pos k i)
  rw [log_threshold] at h₁ h₂
  rw [masked_box hs,rect_cut,← masked_mass Q,mul_div_cancel_left₀ _ hp.ne']
  exact h _ _ h₁ h₂

end Subthree.Run
