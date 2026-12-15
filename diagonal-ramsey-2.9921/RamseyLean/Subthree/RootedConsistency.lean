import Subthree.RootedTableTest

/-! Consistency and weak convergence on every fixed observation. -/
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

def Consistent (μ : ∀ i, Weights (W i)) (H : Table W) :=
  ∀ ⦃P Q : Level W⦄, P ≤ Q → ∀ V, cross μ P V Q (H Q) = test μ P V (H P)

def WeakZero (μ : ∀ i, Weights (W i)) (F : Table W) :=
  ∀ (P : Level W) V, Tendsto (fun Q => cross μ P V Q (F Q)) atTop (𝓝 0)

lemma consistent_of_visible (r : Event W → Event W → ℝ)
    (h : ∀ T S P, ∀ f g, visible T P f → visible S P g → rectangle μ T S P (H P) = r T S) :
    Consistent μ H := by
  intro P Q hp V
  obtain ⟨t,ht⟩ := (show Q.Finer P from hp)
  rw [← cross_self,cross,cross]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  have he (w : P.Label) := visible_event (P := P) (Q := P) (t := id) (fun _ _ => rfl) w
  rw [h _ _ _ _ _ (visible_event ht a) (visible_event ht b),h _ _ _ _ _ (he a) (he b)]

lemma weak_of_rectangle
    (h : ∀ T S, Tendsto (fun Q => rectangle μ T S Q (F Q)) atTop (𝓝 0)) :
    WeakZero μ F := by
  intro P V
  have ht := tendsto_finsetSum univ fun a _ => tendsto_finsetSum univ fun b _ =>
    (h (P.event a) (P.event b)).const_mul (V a b)
  simpa only [mul_zero,sum_const_zero] using! ht

lemma Consistent.test (h : Consistent μ H) (ht : ∀ i w, t (Q.tag i w) = P.tag i w)
    (V : P.Label → P.Label → ℝ) :
    Rooted.test μ Q (pull t V) (H Q) = Rooted.test μ P V (H P) := by
  rw [← cross_eq ht]
  exact h (show P ≤ Q from ⟨_,ht⟩) V

end Subthree.Frob.Tensor.Rooted
