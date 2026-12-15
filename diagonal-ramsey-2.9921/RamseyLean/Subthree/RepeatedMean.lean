import Subthree.BoundedEvaluation

/-! Repeat every slot of each sampled row. Its expected tensor
pairs identically with all the layouts and has known squared norm. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

open Overlaps
variable {W : ℕ → Type} [∀ i, Fintype (W i)]
  (μ : ∀ i, Weights (W i)) (T : ∀ i, W i → Vec (I i))
variable (X : ∀ i, W i → A → Vec (I i))

def tensors (i : ℕ) (w : W i) : Vec (A → I i) := word (X i w)

def batch (s i : ℕ) : Vec ((A × Fin (2*s)) → I i) :=
  meanVec (μ i) fun w => copies (Equiv.refl _) (tensors X i w)

lemma batch_square (s i : ℕ) :
    ‖batch μ X s i‖^2 = gramMoment (μ i) (tensors X i) (2*s) := by
  simp only [batch,mean_square,gramMoment,Weights.avg,kernel,copies_inner,Fintype.card_fin]

lemma layout_identity {V : Type} [Fintype V] (a : A) (p : Layout a C) (z : Vec (A → V))
    (x : A → Vec (V)) :
    ⟪copies (arrange a p) z,copies (Equiv.refl (A × C)) (word x)⟫ =
    ⟪z,word x⟫ ^ Fintype.card C := by
  rw [copies_word (Equiv.refl _) x (fun t => x t.1) (fun _ _ => rfl)]
  exact copies_test _ z x _ (fun _ _ => rfl)

lemma batch_test (a : A) (s i : ℕ) (p : Layout a (Fin (2*s))) (z : Vec (A → I i)) :
    ⟪copies (arrange a p) z,batch μ X s i⟫ = evaluation (μ i) (tensors X i) z (2*s) := by
  rw [batch,mean_test,evaluation]
  apply congrArg (μ i).mean
  funext w
  rw [tensors, layout_identity, Fintype.card_fin]

variable {μ X}

def gathered (h : HasMoments μ (tensors X)) (s : ℕ) :
    Seq (Slots (A × Fin (2*s)) I) :=
  Ultra.Seq.mk (H := Slots (A × Fin (2*s)) I) (batch μ X s)
    (bounded_square (h s) (Eventually.of_forall fun i => (batch_square μ X s i).le))

end Tensor
end Subthree.Frob
