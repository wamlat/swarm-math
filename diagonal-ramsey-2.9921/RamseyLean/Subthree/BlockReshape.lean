import Subthree.PairPositions
import Subthree.ManyOperators

/-! Flattening a product of pair tensors gives a product of the individual rectangular maps after reindexing. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Retain
variable {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix I J ℝ} {Y : Matrix J K ℝ} {A : Matrix I J ℝ} {Z : Matrix K L ℝ}

variable {A B C₀ D₀ : Type}
  {ι κ : D₀ → Type}

variable (g : B ⊕ C₀ ≃ A) (e : Bool × D₀ ≃ A)
open scoped Classical

omit [Fintype I] in
lemma read_block (u : (Σ d, Pos (inside g e d)) ≃ B)
    (v : (Σ d, Neg (inside g e d)) ≃ C₀)
    (hu : ∀ d a, g (.inl (u ⟨d,a⟩)) = e (a,d))
    (hv : ∀ d a, g (.inr (v ⟨d,a⟩)) = e (a,d)) (x : B → I) (y : C₀ → I) (d : D₀) :
    (fun a => glue g I (x,y) (e (a,d))) =
      splitBy (inside g e d) I (pack _ u I x d,pack _ v I y d) := by
  funext a
  by_cases h : inside g e d a
  · rw [split_true _ _ _ _ h,← hu d ⟨a,h⟩,glue_left]
    rfl
  rw [split_false _ _ _ _ h,← hv d ⟨a,h⟩,glue_right]
  rfl

variable [Fintype B] [DecidableEq B] [Fintype C₀] [DecidableEq C₀]
  [Fintype D₀] [DecidableEq D₀]

lemma blocks_op (z : D₀ → Vec (Bool → I)) (w : D₀ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i, Op (flat (splitBy (inside g e i) I) (z i)) (w i)) :
    Op (flat (glue g I) (blocks e z)) (∏ i, w i) := by
  obtain ⟨u,hu⟩ := left_pack g e
  obtain ⟨v,hv⟩ := right_pack g e
  let F := fun i => flat (splitBy (inside g e i) I) (z i)
  have he : flat (glue g I) (blocks e z) =
      Slots.relabel (many F) (pack _ u I).symm (pack _ v I).symm := by
    ext x y
    change (∏ d, z d (fun a => glue g I (x,y) (e (a,d))) ()) = _
    simp_rw [read_block g e u v hu hv]
    rfl
  rw [he]
  intro _ _ Z
  exact Slots.relabel_op (many_op (ι := fun i => Pos (inside g e i) → I)
    (κ := fun i => Neg (inside g e i) → I) F w hw hz) (prod_nonneg fun i _ => hw i)
    (pack _ u I).symm (pack _ v I).symm Z

end Retain

end Residual

end Subthree.Frob
