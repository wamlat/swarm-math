import Subthree.PairProjection

/-! If the pairing conclusion holds on all smaller orders, the
remaining part of a weighted moment is primitive at this order. -/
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

variable (q : B ⊕ C ≃ A) (x : Seq (Slots B I)) (y : Seq (Slots C I))
  (hd : Diffuse μ T) (hb : Captured h B) (hc : Captured h C)
include hd hb hc

lemma remainder_cut (f : Mask W) (hp : image x ∈ (pairs h B)ᗮ ∨ image y ∈ (pairs h C)ᗮ) :
    ⟪remainder h (image (mass A h f)),image (combine q x y)⟫ = 0 := by
  have hv := cut_space h q x y hd hp
  have hz := split_zero h q x y f (hp.imp hb.null hc.null)
  rw [remainder,inner_sub_left,real_inner_comm (image (combine q x y)),hz,
    (Submodule.mem_orthogonal _ _).mp hv _ ((pairs h A).starProjection_apply_mem _),sub_zero]

lemma remainder_split (f : Mask W) :
    ⟪remainder h (image (mass A h f)),image (combine q x y)⟫ = 0 := by
  rw [← attach_right]
  apply pairing_cases h
  · intro u hu
    rw [attach_right,← attach_left]
    apply pairing_cases h
    · intro v hv
      rw [attach_left]
      exact (Submodule.mem_orthogonal' _ _).mp (remainder_perp h _) _
        (fused_space h q u v hu hv)
    intro v hv
    rw [attach_left]
    exact remainder_cut h q u v hd hb hc f (.inr hv)
  intro u hu
  rw [attach_right]
  exact remainder_cut h q u y hd hb hc f (.inl hu)

omit hb hc in
theorem primitive_remainder
    (ih : ∀ (B : Type) [Fintype B] [DecidableEq B], 0 < Fintype.card B →
      Fintype.card B < Fintype.card A → Captured h B) (f : Mask W) :
    Primitive (remainder h (image (mass A h f))) := by
  intro B C _ _ _ _ _ _ e u v
  have hl := Fintype.card_pos (α := B)
  have hr := Fintype.card_pos (α := C)
  have he := Fintype.card_congr e
  rw [Fintype.card_sum] at he
  exact remainder_split h e u v hd (ih B hl (by omega)) (ih C hr (by omega)) f

end Tensor
end Subthree.Frob
