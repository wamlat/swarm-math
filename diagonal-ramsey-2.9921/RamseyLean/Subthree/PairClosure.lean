import Subthree.AttachBlock

/-! Pass the cut and union criteria to closed spans. For the union
we fix one factor at a time. -/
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

lemma pairs_perp {v : Space (Slots A I)}
    (hv : ∀ u ∈ pairTerms h A, ⟪u,v⟫ = 0) : v ∈ (pairs h A)ᗮ := by
  rw [pairs,Submodule.orthogonal_closure,Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx => exact hv x hx
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
  | smul r x _ hx => rw [real_inner_smul_left,hx,mul_zero]

lemma pairs_map (F : Space (Slots B I) →L[ℝ] Space (Slots A I))
    (hu : ∀ u ∈ pairTerms h B, F u ∈ pairs h A)
    {x : Space (Slots B I)} (hx : x ∈ pairs h B) : F x ∈ pairs h A := by
  have hs : pairs h B ≤ (pairs h A).comap F.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · exact Submodule.span_le.mpr fun v hv => hu v hv
    exact (Submodule.span ℝ (pairTerms h A)).isClosed_topologicalClosure.preimage F.continuous
  exact hs hx

variable (q : B ⊕ C ≃ A) (x : Seq (Slots B I)) (y : Seq (Slots C I))

theorem cut_space (hd : Diffuse μ T)
    (hp : image x ∈ (pairs h B)ᗮ ∨ image y ∈ (pairs h C)ᗮ) :
    image (combine q x y) ∈ (pairs h A)ᗮ := by
  apply pairs_perp
  rintro _ ⟨D,_,_,e,f,rfl⟩
  exact cut_term h q x y hd e f hp

theorem fused_space (hx : image x ∈ pairs h B) (hy : image y ∈ pairs h C) :
    image (combine q x y) ∈ pairs h A := by
  rw [← attach_right]
  refine pairs_map h _ ?_ hx
  rintro _ ⟨D,_,_,g,f,rfl⟩
  rw [attach_right,← attach_left]
  refine pairs_map h _ ?_ hy
  rintro _ ⟨E,_,_,r,k,rfl⟩
  rw [attach_left]
  have he : pairedVector h (fuse q g r) (Sum.elim f k) =
      combine q (pairedVector h g f) (pairedVector h r k) := by
    apply Ultra.Seq.ext
    intro i
    have hu : (fun d => (mass Bool h (Sum.elim f k d)).val i) =
        Sum.elim (fun d => (mass Bool h (f d)).val i) (fun t => (mass Bool h (k t)).val i) := by
      funext d
      cases d <;> rfl
    change blocks _ (fun d => (mass Bool h (Sum.elim f k d)).val i) = _
    rw [hu]
    exact blocks_fuse _ _ _ _ _
  rw [← he]
  exact paired_member h _ _

end Tensor
end Subthree.Frob
