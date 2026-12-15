import Subthree.ReshapeMoment

/-! At a split that separates its two slots a pair contributes one covariance operator. -/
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

omit [Fintype W] [Fintype I] in
lemma one_index [Fintype B] [Unique B] (x : W → Vec I) (w : W) (i : B → I) :
    copiesOf B x w i () = x w (i default) () := by
  rw [copiesOf,word_const,Fintype.prod_unique]

lemma one_cross [Fintype B] [DecidableEq B] [Unique B]
    [Fintype C₀] [DecidableEq C₀] [Unique C₀] (g : B ⊕ C₀ ≃ Bool)
    (hp : Prior μ x n d b a C) {f : W → ℝ} (hm : 0 ≤ M) (hf : ∀ w, |f w| ≤ M) :
    Op (flat (glue g I) (moment μ (copiesOf Bool x) f)) (M*b/n) := by
  have he : flat (glue g I) (moment μ (copiesOf Bool x) f) =
      Slots.relabel (Quad.cov μ x f) (Equiv.funUnique B I).symm
        (Equiv.funUnique C₀ I).symm := by
    ext i j
    rw [reshape_moment,general_cross]
    simp only [one_index,Slots.relabel,Matrix.submatrix_apply,Quad.cov_entry]
    rfl
  rw [he]
  intro _ _ Z
  exact Slots.relabel_op (cov_op hp hm hf) (div_nonneg (mul_nonneg hm hp.cost.le)
    hp.power.le) _ _ Z

lemma separated (p : Bool → Prop) [DecidablePred p] (hs : Fintype.card (Pos p) = 1)
    (hp : Prior μ x n d b a C) {f : W → ℝ} (hm : 0 ≤ M) (hf : ∀ w, |f w| ≤ M) :
    Op (flat (splitBy p I) (moment μ (copiesOf Bool x) f)) (M*b/n) := by
  have ht : Fintype.card (Neg p) = 1 := by
    rw [Fintype.card_subtype_compl p,Fintype.card_bool,hs]
  obtain ⟨u,hu⟩ := Fintype.card_eq_one_iff.mp hs
  obtain ⟨v,hv⟩ := Fintype.card_eq_one_iff.mp ht
  let _ : Unique (Pos p) := ⟨⟨u⟩,hu⟩
  let _ : Unique (Neg p) := ⟨⟨v⟩,hv⟩
  intro _ _ Z
  exact one_cross (Equiv.sumCompl p) hp hm hf Z

end Retain

end Residual

end Subthree.Frob
