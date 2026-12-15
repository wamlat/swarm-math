import Subthree.RootedProductTest

/-! Uniform approximation measured by tests visible at the coarser level. -/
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

def Approximated (μ : ∀ i, Weights (W i)) (H : Table W) :=
  ∃ r : Level W → ℝ, Tendsto r atTop (𝓝 0) ∧
    ∀ ⦃P Q : Level W⦄, P ≤ Q → ∀ V : P.Label → P.Label → ℝ, (∀ i j, |V i j| ≤ 1) →
      |cross μ P V Q (H Q) - test μ P V (H P)| ≤ r P

theorem Consistent.approximated (h : Consistent μ H) : Approximated μ H := by
  refine ⟨fun _ => 0,tendsto_const_nhds,?_⟩
  intro P Q hp V _
  rw [h hp,sub_self,abs_zero]

theorem product_approx (h : RegularTable μ H) (g : RegularTable μ G) :
    Approximated μ (fun P a b => H P a b * G P a b) := by
  let M := ⨆ Q, size μ H Q
  let N := ⨆ Q, size μ G Q
  have hv := (h.small.mul_const N).sqrt.add (g.small.mul_const M).sqrt
  rw [zero_mul,zero_mul,Real.sqrt_zero,add_zero] at hv
  refine ⟨_,hv,?_⟩
  intro P Q hp V hV
  obtain ⟨t,ht⟩ := (show Q.Finer P from hp)
  rw [cross_eq ht]
  have he : test μ P V (fun i j => H P i j * G P i j) =
      test μ Q (pull t V) (fun i j => pull t (H P) i j * pull t (G P) i j) :=
    (pull_avg ht (fun i j => V i j * (H P i j * G P i j))).symm
  rw [he]
  refine (product_test μ (V := pull t V) (fun _ _ => hV _ _) _ _ _ _).trans ?_
  rw [pull_square ht]
  exact add_le_add
    (sqrt_le_sqrt (mul_le_mul (h.control ht) (le_ciSup g.bounded Q) (square_nn _ _ _)
      ((square_nn _ _ _).trans (h.control ht))))
    (sqrt_le_sqrt (mul_le_mul (g.control ht) (le_ciSup h.bounded P) (square_nn _ _ _)
      ((square_nn _ _ _).trans (g.control ht))))

end Subthree.Frob.Tensor.Rooted
