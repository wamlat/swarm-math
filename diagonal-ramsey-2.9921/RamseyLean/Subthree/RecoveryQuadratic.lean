import Subthree.RecoveryPacked

/-! One quadratic array and one positive cutoff suffice for every future split, including arbitrarily fine refinements. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Cells
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K W V : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {p q i : ℕ} {n : ℕ → ℕ} {C b ε δ : ℝ}
  {x : ∀ i, W i → Vec (K i)} {Z : Event W → Seq (Cols K)} {L : ℕ → Level W}
variable {D : RowOp W n} {G : Set (Generator W I n)} {E : Projector W} {T : Generator W I n}
variable [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
  {y : ∀ i, W i → Vec (I i)} {z : ∀ i, W i → Vec (J i)}

def Captures (D : RowOp W n) (μ : ∀ i, Weights (W i)) (y : ∀ i, W i → Vec (I i))
    (z : ∀ i, W i → Vec (J i)) (δ ε : ℝ) (i : ℕ) :=
  ∀ (A : Type) [Fintype A] (P : Split (μ i) A)
    (R : Coordinates P (y i) (z i) (n i) δ),
    ‖D.rep.val i - D.rep.val i * R.proj‖ < ε

theorem uniform_quadratic (hd : D.elem ∈ Generator.generated (Quad.family μ I n))
    (hn : Tendsto n U atTop) (hr : Quad.Room I n) (he : 0 < ε)
    (z : ∀ i, W i → Vec (J i)) :
    ∃ y : ∀ i, W i → Vec (I i), Quad.Family μ n y ∧
      ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in U, ∀ δ : ℝ, 0 < δ → δ ≤ b → Captures D μ y z δ ε i := by
  obtain ⟨T,⟨y,hy,hT⟩,t,ht,hq⟩ := packed_test hd (Quad.packed hn hr) he
  refine ⟨y,hy,?_⟩
  obtain ⟨k,C,hk⟩ := hy
  obtain ⟨b,hb,hδ⟩ := accuracy_scale ht C k
  refine ⟨b,hb,?_⟩
  filter_upwards [hq,hk] with i hi hh δ hp hl A _ P R
  apply hi _ R.isProj
  rw [← norm_neg,neg_sub]
  change ‖(√(n i:ℝ))⁻¹ • T.T i - R.proj * ((√(n i:ℝ))⁻¹ • T.T i)‖^2 ≤ t
  rw [hT]
  have hu := (R.recover_features hh).trans (hδ δ hp hl)
  rw [Matrix.sub_mul,Matrix.one_mul] at hu
  exact hu

end Subthree.Frob.Residual.Retain
