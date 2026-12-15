import Subthree.RootedSuppression

/-! Rectangular products of actual Gram entries converge to the same mixed moment. -/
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
variable (X Y : Side μ I A) (e : B ⊕ C ≃ A) (T S : Event W) (P : Level W)

def Side.entry (i : ℕ) (u v : W i) := ∏ a, ⟪X.X i u a,Y.X i v a⟫

def actual (i : ℕ) := (μ i).avg fun u v => mark T i u * mark S i v * X.entry Y i u v

lemma moment_pair (i : ℕ) :
    ⟪moment (μ i) (tensors X.X i) (mark T i),moment (μ i) (tensors Y.X i) (mark S i)⟫ =
      actual X Y T S i := by
  rw [actual,Weights.avg_rows,real_inner_comm,moment_test]
  apply congrArg (μ i).mean
  funext u
  rw [real_inner_comm,moment_test,← Weights.mean_scale]
  apply congrArg (μ i).mean
  funext v
  rw [tensors,tensors,word_inner,Side.entry,mul_assoc]

theorem actual_lim :
    Tendsto (actual X Y T S) U (𝓝 ⟪X.mass T,Y.mass S⟫) := by
  apply (image_inner (X.full.weighted (Cells.indicator T))
    (Y.full.weighted (Cells.indicator S))).congr'
  exact Eventually.of_forall (moment_pair X Y T S)

theorem rectangle_moment (a : A) :
    Tendsto (fun Q => rectangle μ T S Q (sumCell X Y Q a)) atTop
      (𝓝 (limit (actual X Y T S))) := by
  rw [limit,(actual_lim X Y T S).limUnder_eq]
  exact moment_formula _ _ _ _ _

end Subthree.Frob.Tensor.Rooted
