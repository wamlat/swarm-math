import Subthree.RunSelectLaws

/-! Failure of a deleted price supplies a single sequence with all selections from Sections 33–35. -/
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

open Rates
variable {f g : ℕ → ℝ}

variable {Y : R.Keeps i} {σ₀ ρ₀ : Weights (R.Row i)}

variable {ξ : ℝ}

variable {Z : ∀ i, R.Keeps i} {π₀ θ μ₁ τ : ∀ i, Weights (R.Row i)}

variable {Γ : ∀ i, Bool → Weights (R.Col i)} {γ₀ : Bool → Weights (R.Col i)}


structure DeletionWitness (R : Run P) where
  j : Bool
  t : ℝ
  F : ℝ
  ξ : ℝ
  M : ℝ
  exponent : ℕ
  range : t ∈ Set.Ico (0:ℝ) 1
  cap : 1 ≤ F
  strict : R.deletedPrice j t < F
  pos : 0 < ξ
  small : ξ < 1
  masks : ∀ i, R.Keeps i
  initial : ∀ i, Weights (R.Row i)
  σ : ∀ i, Weights (R.Row i)
  ρ : ∀ i, Weights (R.Row i)
  γ : ∀ i, Bool → Weights (R.Col i)
  chosen : ∀ᶠ i in U, R.Selected j t F (R.deletedPrice j t) ξ M exponent i
    (masks i) (initial i) (σ i) (ρ i) (γ i)

theorem deletion_witness (h : ¬ R.Deletions) : Nonempty R.DeletionWitness := by
  unfold Deletions at h
  push Not at h
  obtain ⟨j,r,F,hf,hh⟩ := h
  have ht := ratio_bounds r
  have hd := R.deletedPrice_pos j r.val
  have hu : R.deletedPrice j r.val < F :=
    lt_of_not_ge fun h' => hh (R.deletion_of_cap j ht.1 (zero_lt_one.trans_le hf) h')
  obtain ⟨k,M,ξ,Z,π₀,θ,he,hx,hc⟩ := failure_candidates hh ht hf hd.le
  obtain ⟨μ₁,τ,Γ,hl⟩ := select_laws hc ht hf hd.le he
  have ht' : (r.val:ℝ) < 1 := by exact_mod_cast r.property.2
  exact ⟨j,r.val,F,ξ,M,k,⟨ht.1,ht'⟩,hf,hu,he,hx,Z,π₀,μ₁,τ,Γ,hl⟩

end Subthree.Run
