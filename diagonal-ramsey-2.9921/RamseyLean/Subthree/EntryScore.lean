import Subthree.WeightedRoot

/-! The entrywise optimizing test compares the scalar rational sum to the spectral score. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

def witness (μ : Weights W) (R : Matrix W W ℝ) (t : ℝ) :=
  Matrix.of fun i j => optimizer (R i j^2) (μ.mass i*μ.mass j) t

lemma entry_identity (μ : Weights W) (R : Matrix W W ℝ) (t : ℝ) :
    test (joint R) (independent μ) t =
      2*⟪R,weighted R (witness μ R t)⟫ - (1-t)*‖weighted R (witness μ R t)‖^2 -
        t*(∑ i, ∑ j, μ.mass i*μ.mass j*witness μ R t i j^2) := by
  simp only [test,joint,independent,Fintype.sum_prod_type,inner_entries,norm_square,
    weighted,witness,Matrix.of_apply,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [optimum]
  ring

lemma Balanced.entry_bound [DecidableEq W] (h : Balanced μ R) (ht : 0 ≤ t) :
    test (joint R) (independent μ) t ≤ score R (weighted R (witness μ R t)) t := by
  rw [entry_identity,score]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (h.weighted_bound _) ht) _

lemma Balanced.fractions [DecidableEq W] {A : Axes W} {e : W → ℝ}
    (h : Balanced μ (A.mat e)) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    test (joint (A.mat e)) (independent μ) t ≤
      test (fun i => e i^2) (fun i => (e i^2)^2) t :=
  (h.entry_bound ht.1.le).trans (score_bound A e _ ht)


end Coupling

end Subthree.Frob
