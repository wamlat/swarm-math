import Subthree.RunSupportLimit

/-! A set is typical when its complement has vanishing cell and column mass in the order of the hierarchy limits. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}

variable {D H : Level R.Row}
variable {k l : ℕ} {α : ℝ} {M : Level R.Row} (G : R.MixedHierarchy E Z j α M)
variable {A : Type} [Fintype A] {p q : ℕ}
open Retain.Chaos
variable (h : H.Finer D) (B : R.CellCharts Z j y δ H i)
open MeasureTheory Regular
variable {f : ScalarTest}
open Regular.Frame
open Ent.Normal (pair_inner pair_norm)
variable {g : ScalarTest} {r c : ℝ} {x z : ℝ → (ℕ → ℝ) → ℝ}
variable {K D₀ : ℝ} {F₁ F₂ : Sample → ℝ}
open scoped Classical
variable {A₁ A₂ : Set Sample}

def outside (A : Set Sample) (X : Sample) : ℝ := if X ∈ A then 0 else 1

lemma outside_anti (h : A₁ ⊆ A₂) (X : Sample) : outside A₂ X ≤ outside A₁ X := by
  unfold outside
  split_ifs with hx hy hy
  · exact le_rfl
  · exact zero_le_one
  · exact (hx (h hy)).elim
  exact le_rfl

lemma outside_inter (A₁ A₂ : Set Sample) (X : Sample) :
    outside (A₁ ∩ A₂) X ≤ outside A₁ X + outside A₂ X := by
  by_cases h₁ : X ∈ A₁ <;> by_cases h₂ : X ∈ A₂ <;> simp [outside,h₁,h₂]

def MixedHierarchy.typical : Filter Sample where
  sets := {A | ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ l in atTop, ∀ hkl : k ≤ l,
    ∀ᶠ i in U, ∀ B : G.Charts l i, sampleMean (G.nested hkl) B (outside A) < ε}
  univ_sets := by
    intro ε he
    exact Eventually.of_forall fun k => Eventually.of_forall fun l hkl =>
      Eventually.of_forall fun i B => by simpa [sampleMean,outside,Weights.mean_const] using he
  sets_of_superset := by
    intro A₁ A₂ h₁ h₂ ε he
    filter_upwards [h₁ ε he] with k hk
    filter_upwards [hk] with l hl
    intro hkl
    filter_upwards [hl hkl] with i hi B
    exact (sampleMean_mono _ B (fun _ _ => outside_anti h₂ _)).trans_lt (hi B)
  inter_sets := by
    intro A₁ A₂ h₁ h₂ ε he
    filter_upwards [h₁ _ (half_pos he),h₂ _ (half_pos he)] with k hk₁ hk₂
    filter_upwards [hk₁,hk₂] with l hl₁ hl₂
    intro hkl
    filter_upwards [hl₁ hkl,hl₂ hkl] with i hi₁ hi₂ B
    apply lt_of_le_of_lt (sampleMean_mono _ B (F₂ := fun X => outside A₁ X + outside A₂ X)
      (fun _ _ => outside_inter _ _ _))
    rw [sampleMean_add]
    exact (add_lt_add (hi₁ B) (hi₂ B)).trans_eq (add_halves ε)

end Subthree.Run
