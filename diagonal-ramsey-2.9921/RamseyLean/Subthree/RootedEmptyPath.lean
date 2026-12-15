import Subthree.RootedLivePath

/-! The empty moment is one along any live path, including complements of full blocks. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells
variable {P Q L : Level W} {t : Q.Label → P.Label} {a b c d M N ε : ℝ}
variable {H F G : Table W}
open MeasureTheory
open scoped ENNReal
variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z}
  {F₁ F₂ : ℕ → Z → ℝ} {p : ℕ → Level W}
variable (D : Trajectory μ p ρ)

variable (X Y : Side μ I A) [IsEmpty A]

lemma empty_entry_mass (T S : Event W) :
    ⟪X.mass T,Y.mass S⟫ = prob μ T * prob μ S := by
  apply tendsto_nhds_unique (actual_lim X Y T S)
  apply ((prob_lim μ T).mul (prob_lim μ S)).congr'
  filter_upwards with i
  simp only [actual,Side.entry,univ_eq_empty,prod_empty,mul_one,Weights.avg_rows,
    Weights.mean_scale,Weights.mean_right]

lemma empty_moment (a b : P.Label) (ha : prob μ (P.event a) ≠ 0)
    (hb : prob μ (P.event b) ≠ 0) : momentCell X Y P a b = 1 := by
  change ⟪(prob μ (P.event a))⁻¹ • X.mass (P.event a),
    (prob μ (P.event b))⁻¹ • Y.mass (P.event b)⟫ = 1
  rw [real_inner_smul_left,real_inner_smul_right,empty_entry_mass]
  field_simp

theorem empty_path {z : Z} (h : D.Live z) : D.atLimit (momentCell X Y) z = 1 := by
  have ht (n : ℕ) : D.read (momentCell X Y) n z = 1 :=
    empty_moment X Y _ _ (h n).1 (h n).2
  unfold Trajectory.atLimit pointLimit
  simp only [ht]
  exact tendsto_const_nhds.liminf_eq

end Subthree.Frob.Tensor.Rooted
