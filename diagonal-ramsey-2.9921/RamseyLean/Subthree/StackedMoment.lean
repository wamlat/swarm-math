import Subthree.StackedValues

/-! Packing a mixed moment gives the ordinary tensor average of the stacked rows. -/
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

namespace Grouping
open Slots Coupling
open scoped Classical
variable {A B C₀ D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C₀] [DecidableEq C₀] [Fintype D] [DecidableEq D]
  {f : W → ℝ} {F G : ℕ → ℝ} {H M d r₀ ε δ : ℝ}

open Padded (slot slot_norm slot_bound)
open Localize (padRows pad_read pad_energy pad_envelope)
variable {E H₀ : Type} [Fintype E] [DecidableEq E] [Fintype H₀] [DecidableEq H₀]
  {g : B ⊕ C₀ ≃ A} {z : Vec (A → I)}

variable [DecidableEq I]

omit [Fintype W] in
lemma stacked_word (x : W → Vec I) (y : W → Vec (C₀ → I)) (w : W)
    (g : B ⊕ C₀ ≃ A) :
    pack g (box (glue g I) (word (fun _ : B => x w)) (y w)) =
      word (fun j => stacked B x y j w) := by
  apply extend_vec _ _ _ _ (stacked_value _ _ _ _)
  rw [box_norm,word_norm,word_norm,Fintype.prod_sum_type]
  simp only [Fintype.prod_unique,stacked,Sum.elim_inl,Sum.elim_inr,pad_size]

def mixed (g : B ⊕ C₀ ≃ A) (μ : Weights W) (x : W → Vec I) (y : W → Vec (C₀ → I)) :=
  meanVec μ fun w => box (glue g I) (word (fun _ : B => x w)) (y w)

lemma stacked_average (g : B ⊕ C₀ ≃ A) (μ : Weights W) (x : W → Vec I)
    (y : W → Vec (C₀ → I)) :
    pack g (mixed g μ x y) = Trim.averageWord μ (stacked B x y) := by
  rw [mixed,Trim.averageWord,meanVec,meanVec,pack,Matrix.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Matrix.mul_smul,← stacked_word x y w g]
  rfl

end Grouping

end Residual

end Subthree.Frob
