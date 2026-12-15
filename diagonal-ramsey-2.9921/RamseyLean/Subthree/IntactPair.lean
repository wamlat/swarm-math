import Subthree.RightTest

/-! An intact pair on the untouched side is orthogonal to every right test of a primitive tensor. -/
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

variable (g : B ⊕ C ≃ A) (k : B ⊕ D ≃ E) (z : Seq (Slots A I))
  (X : Test (Arr C I) (Arr D I))

theorem intact [Nonempty C] (hz : Primitive (image z)) (hm : HasMoments μ x)
    (e : Bool × H ≃ E) (f : H → Mask W) (j : H) (hj : ∀ t, inside k e j t) :
    ⟪image (applyRight g k z X),image (pairedVector hm e f)⟫ = 0 := by
  classical
  let q := fun a => (e.symm a).2 = j
  have hu : ∃ a, fixed g k q a := by
    obtain ⟨b,hb⟩ := hj false
    exact ⟨_,b,rfl,by simp [q,hb]⟩
  have hv : ∃ a, ¬fixed g k q a := by
    refine ⟨g (.inr (Classical.arbitrary C)),?_⟩
    rintro ⟨b,hb,_⟩
    exact Sum.inl_ne_inr (g.injective hb)
  rw [test_adjoint]
  apply primitive_factor hz _ hu hv
  intro i
  exact keep_factors g k q (inside_support k e hj)
    (one_factor e j (fun t => (mass Bool hm (f t)).val i)) (X.flip.val i)

end Retain

end Residual

end Subthree.Frob
