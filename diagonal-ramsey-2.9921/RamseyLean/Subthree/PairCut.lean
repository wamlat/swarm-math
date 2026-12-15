import Subthree.PairBase

/-! Every generating pairing is orthogonal to split products with
one factor perpendicular to its own pairing space. -/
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

variable {μ T} (h : HasMoments μ T)

variable [Fintype D] [DecidableEq D]

variable (q : B ⊕ C ≃ A) (x : Seq (Slots B I)) (y : Seq (Slots C I))

lemma combine_inner (u : Seq (Slots B I)) (v : Seq (Slots C I)) :
    ⟪image (combine q u v),image (combine q x y)⟫ =
      ⟪image u,image x⟫ * ⟪image v,image y⟫ :=
  boxes_inner (I := fun i => B → I i) (J := fun i => C → I i)
    (K := fun i => A → I i) (fun i => glue q (I i)) u x v y

theorem cut_term (hd : Diffuse μ T)
    (e : Bool × D ≃ A) (f : D → Mask W)
    (hp : image x ∈ (pairs h B)ᗮ ∨ image y ∈ (pairs h C)ᗮ) :
    ⟪image (pairedVector h e f),image (combine q x y)⟫ = 0 := by
  classical
  by_cases he : Crosses e q
  · obtain ⟨d,hp',hn⟩ := he
    exact assembled_crossing e (fun d => mass Bool h (f d)) d
      (hd.pair h Fintype.card_bool (f d)) (firstSide q) hp' hn _ (fun i =>
      box_factors (firstSide q) q (first_left q) (first_right q) (x.val i) (y.val i))
  obtain ⟨l,g,r,hg,hr⟩ := intact e q he
  have hv : pairedVector h e f = combine q
      (pairedVector h g (fun d => f d.val)) (pairedVector h r (fun d => f d.val)) := by
    apply Ultra.Seq.ext
    exact fun i => intact_product e q l g r hg hr (fun d => (mass Bool h (f d)).val i)
  rw [hv,combine_inner]
  rcases hp with hp|hp
  · rw [(Submodule.mem_orthogonal _ _).mp hp _ (paired_member h g _),zero_mul]
  rw [(Submodule.mem_orthogonal _ _).mp hp _ (paired_member h r _),mul_zero]

end Tensor
end Subthree.Frob
