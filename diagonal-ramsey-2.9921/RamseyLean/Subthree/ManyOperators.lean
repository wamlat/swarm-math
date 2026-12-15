import Subthree.GraphThirdVanish

/-! A product of independent rectangular kernels acts with the product of the operator bounds. -/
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

def many [Fintype D₀] (F : ∀ i, Matrix (ι i) (κ i) ℝ) :
    Matrix (∀ i, ι i) (∀ i, κ i) ℝ := Matrix.of fun x y => ∏ i, F i (x i) (y i)

variable [Fintype D₀] [DecidableEq D₀] [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]

omit [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] in
lemma many_step (F : ∀ i, Matrix (ι i) (κ i) ℝ) (d₀ : D₀) :
    many F = Slots.relabel
      (Quad.kron (F d₀) (many fun i : {j // j ≠ d₀} => F i))
      (Equiv.piSplitAt d₀ ι).symm (Equiv.piSplitAt d₀ κ).symm := by
  ext x y
  exact Fintype.prod_eq_mul_prod_subtype_ne (fun i => F i (x i) (y i)) d₀

lemma many_aux (m : ℕ) : ∀ {S : Type} [Fintype S] [DecidableEq S] {α β : S → Type}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] (_ : Fintype.card S ≤ m)
    (F : ∀ i, Matrix (α i) (β i) ℝ) (w : S → ℝ), (∀ i, 0 ≤ w i) →
      (∀ i, Op (F i) (w i)) → Op (many F) (∏ i, w i) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
  intro D₀ _ _ ι κ _ _ hm F w hw hf
  by_cases ht : Nonempty D₀
  · let i := Classical.arbitrary D₀
    have hj : Fintype.card {j // j ≠ i} < m := by
      apply lt_of_lt_of_le _ hm
      rw [Fintype.card_subtype_compl (fun j => j = i),Fintype.card_subtype_eq]
      exact Nat.sub_lt Fintype.card_pos Nat.one_pos
    have hr : Op (many fun j : {j // j ≠ i} => F j)
        (∏ j : {j // j ≠ i}, w j) :=
      ih _ hj (α := fun j : {j // j ≠ i} => ι j) (β := fun j => κ j)
        le_rfl (fun j => F j) (fun j => w j) (fun j => hw j) (fun j => hf j)
    have hn : 0 ≤ ∏ j : {j // j ≠ i}, w j := prod_nonneg fun j _ => hw j
    rw [many_step F i,Fintype.prod_eq_mul_prod_subtype_ne w i]
    exact Slots.relabel_op (Quad.kron_op (hf i) hr (hw i) hn) (mul_nonneg (hw i) hn) _ _
  have : IsEmpty D₀ := not_nonempty_iff.mp ht
  intro X
  refine Op.weaken (op_of_frob (many F)) ?_ X
  apply le_of_sq_le_sq _ (prod_nonneg fun i _ => hw i)
  simp [norm_square,many]

lemma many_op (F : ∀ i, Matrix (ι i) (κ i) ℝ) (w : D₀ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, Op (F i) (w i)) :
    Op (many F) (∏ i, w i) := many_aux _ le_rfl F w hw hf

end Retain

end Residual

end Subthree.Frob
