import Subthree.RootedAveraging

/-! The cell moments and primitive kernels have consistent integrals on visible rectangles. -/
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

lemma rectangle_inner (u v : P.Label → Rows I) :
    rectangle μ T S P (fun a b => ⟪u a,v b⟫) =
      ⟪sumOver μ T P u,sumOver μ S P v⟫ := by
  rw [sumOver,sumOver,sum_inner]
  simp only [rectangle,inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc,mul_left_comm]

lemma moment_visible {f g : P.Label → ℝ} (hf : visible T P f) (hg : visible S P g) :
    rectangle μ T S P (momentCell X Y P) = ⟪X.mass T,Y.mass S⟫ := by
  rw [← X.sum_value T P hf,← Y.sum_value S P hg]
  exact rectangle_inner _ _ _ _ _

lemma cumulant_visible {f g : P.Label → ℝ} (hf : visible T P f) (hg : visible S P g) :
    rectangle μ T S P (cumulantCell X Y P) = ⟪prim A I (X.mass T),prim A I (Y.mass S)⟫ := by
  rw [← X.sum_core T P hf,← Y.sum_core S P hg]
  exact rectangle_inner _ _ _ _ _

end Subthree.Frob.Tensor.Rooted
