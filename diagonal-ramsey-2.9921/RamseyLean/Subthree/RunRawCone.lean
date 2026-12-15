import Subthree.ResponseMultiplier

/-! One trace cap for the responses on all positive coarse cells, before applying the fine normalizations. -/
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

def rawMatrix (j : Bool) (y : ∀ i, R.Row i → Vec (R.quadIndex i)) (T : Event R.Row)
    (i : ℕ) (v : R.Col i) :=
  -Quad.flatten (signal (condition R.rowWeights T i) (productRows (y i) (y i))
    (R.normalized j i) (R.pwr i) v)

theorem raw_cone (j : Bool) (hy : Quad.Family R.rowWeights R.pwr y) :
    ∃ b : ℝ, 0 < b ∧ ∀ T : Event R.Row, 0 < prob R.rowWeights T → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in U, ConeApprox (R.columnWeights j i) (rawMatrix j y T i) b ε := by
  obtain ⟨k,c,h⟩ := hy
  obtain ⟨i,hi,hi'⟩ := (h.and (R.matrix_input j)).exists
  have hc := zero_lt_one.trans_le hi.one
  refine ⟨Signs.jointCost (s.price j) R.δ R.c * c,mul_pos (Ent.from_input hi').pos hc,?_⟩
  intro T hp ε he
  let a := 1 / (prob R.rowWeights T / 2)
  filter_upwards [h,R.matrix_input j,
    (prob_lim R.rowWeights T).eventually (lt_mem_nhds (half_lt_self hp)),
    R.mean_responses j (a^4 * (c^2*2)^2) (A := 1 + √(a*c))
      (le_add_of_nonneg_right (sqrt_nonneg _)) hc he] with i hi hg hf hn
  have hmark (w : R.Row i) : mark T i w = 0 ∨ mark T i w = 1 := by
    unfold mark
    split <;> simp
  obtain ⟨hd,ha,hu⟩ := multiplier_bounds hg.power hg.low (half_pos hp) hf.le
  have hl := hn (masked_fit hi hd hmark ha) (masked_average hi hd hmark hu)
  have heq : rawMatrix j y T i = Ent.Normal.answer (R.rowWeights i) ((R.x i).entries j)
      (maskedRows (rowMultiplier (R.rowWeights i) (mark T i) (R.pwr i) ((R.x i).factor j))
        (mark T i) (y i)) := by
    funext v
    exact masked_identity (condition_density R.rowWeights T i) ((half_pos hp).trans hf)
      hmark (hg.power.le.trans hg.low) _ _ _ _
  rw [heq]
  exact hl

end Subthree.Run
