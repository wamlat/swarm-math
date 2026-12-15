import Subthree.RootedCumulantKernel

/-! A moment on any fixed rectangle is recovered by the sum over the blocks containing the distinguished slot. -/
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

def sumCell (a : A) (b c : P.Label) :=
  ∑ p ∈ choices a, contribution X Y (Equiv.sumCompl p) P b c

lemma sum_rectangle (a : A) :
    rectangle μ T S P (sumCell X Y P a) =
      ∑ p ∈ choices a, rectangle μ T S P (contribution X Y (Equiv.sumCompl p) P) := by
  simp only [rectangle,sumCell,mul_sum]
  rw [sum_comm (s := choices a)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem moment_formula (a : A) :
    Tendsto (fun Q => rectangle μ T S Q (sumCell X Y Q a)) atTop
      (𝓝 ⟪X.mass T,Y.mass S⟫) := by
  simp only [sum_rectangle]
  rw [moment_split a (X.mass T) (Y.mass S)]
  exact tendsto_finsetSum _ fun p _ => contribution_lim _ _ _ _ _

end Subthree.Frob.Tensor.Rooted
