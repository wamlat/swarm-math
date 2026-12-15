import Subthree.ProductProbe

/-! Transfer the test on a factored tensor to the limit along the chosen ultrafilter. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Retain
variable {W : ℕ → Type} [∀ i, Fintype (W i)] 
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

  {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]

theorem primitive_factor {z : Seq (Slots A I)} (hz : Primitive (image z))
    (p : A → Prop) [DecidablePred p] (hu : ∃ a, p a) (hv : ∃ a, ¬p a)
    (y : Seq (Slots A I)) (hy : ∀ i, Factors p (y.val i)) :
    ⟪image z,image y⟫ = 0 := by
  apply abs_nonpos_iff.mp
  have ht : Tendsto (fun t : ℝ => t*‖image y‖) (𝓝[>] 0) (𝓝 0) := by
    have hs : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using hs.mul_const ‖image y‖
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t h
  apply le_of_tendsto_of_tendsto (image_inner z y).abs ((image_norm y).const_mul t)
  filter_upwards [hz.weak p hu hv t h] with i hi using probe (hy i) hi

abbrev Arr (B : Type) (I : ℕ → Type) (i : ℕ) := B → I i
abbrev Rect (B C : Type) (I : ℕ → Type) := Mats (Arr B I) (Arr C I)

def mat (g : B ⊕ C ≃ A) (z : Seq (Slots A I)) (i : ℕ) : Rect B C I i :=
  flat (glue g (I i)) (z.val i)

lemma mat_norm (g : B ⊕ C ≃ A) (z : Seq (Slots A I)) (i : ℕ) :
    ‖mat g z i‖ = ‖z.val i‖ := flat_norm _ _

lemma mat_pair (g : B ⊕ C ≃ A) (z y : Seq (Slots A I)) :
    Tendsto (fun i => ⟪mat g z i,mat g y i⟫) U (𝓝 ⟪image z,image y⟫) :=
  (image_inner z y).congr' (Eventually.of_forall fun _ => (flat_inner _ _ _).symm)

end Retain

end Residual

end Subthree.Frob
