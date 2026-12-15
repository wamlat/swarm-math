import Subthree.RootedConsistency

/-! Both moment kernels are consistent and the error in the recursion is weakly zero. -/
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

lemma moment_consistent : Consistent μ (momentCell X Y) :=
  consistent_of_visible (fun T S => ⟪X.mass T,Y.mass S⟫)
    fun T S P _ _ => moment_visible X Y T S P

lemma cumulant_consistent : Consistent μ (cumulantCell X Y) :=
  consistent_of_visible (fun T S => ⟪prim A I (X.mass T),prim A I (Y.mass S)⟫)
    fun T S P _ _ => cumulant_visible X Y T S P

def remainderTable (a : A) (P : Level W) (b c : P.Label) :=
  momentCell X Y P b c - sumCell X Y P a b c

theorem weak_remainder (a : A) : WeakZero μ (remainderTable X Y a) := by
  apply weak_of_rectangle
  intro T S
  have ht := (moment_formula X Y T S a).const_sub ⟪X.mass T,Y.mass S⟫
  rw [sub_self] at ht
  apply ht.congr'
  filter_upwards [eventually_visible T,eventually_visible S] with P hT hS
  obtain ⟨f,hf⟩ := hT
  obtain ⟨g,hg⟩ := hS
  rw [← moment_visible X Y T S P hf hg]
  simp only [rectangle,remainderTable,mul_sub,sum_sub_distrib]

end Subthree.Frob.Tensor.Rooted
