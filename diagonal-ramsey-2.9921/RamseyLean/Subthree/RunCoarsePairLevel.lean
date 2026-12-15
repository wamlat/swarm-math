import Subthree.RunCoarsePairCell

/-! Uniformize the pair moment over the labels of one fixed ancestor level. -/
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

open Weighted
variable {K : ℕ → Type} [∀ i, Fintype (K i)]
  {x : ∀ i, R.Row i → Vec (K i)} {D H : Level R.Row}
variable {p : ℕ} {z : ∀ i, R.Col i → Vec (K i)}

theorem rawPair_level (j : Bool) (hx : HasMoments R.rowWeights x)
    (D : Level R.Row) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in U, ∀ a : D.Label, 0 < prob R.rowWeights (D.event a) →
      rawPair j x (D.event a) p i ≤ C := by
  have he (a : D.Label) :
      ∃ c : ℝ, ∀ᶠ i in U, 0 < prob R.rowWeights (D.event a) →
        rawPair j x (D.event a) p i ≤ c := by
    by_cases hp : 0 < prob R.rowWeights (D.event a)
    · obtain ⟨b,hb⟩ := rawPair_cell j hx hp p
      exact ⟨b,hb.mono fun _ hi _ => hi⟩
    exact ⟨0,Eventually.of_forall fun _ h => (hp h).elim⟩
  choose c hc using he
  refine ⟨∑ a, |c a|,sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  filter_upwards [eventually_all.mpr hc] with i hi a hp
  exact (hi a hp).trans ((le_abs_self _).trans
    (single_le_sum (f := fun a => |c a|) (fun _ _ => abs_nonneg _) (mem_univ a)))

end Subthree.Run
