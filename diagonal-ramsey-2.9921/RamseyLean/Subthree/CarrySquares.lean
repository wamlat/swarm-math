import Subthree.QuadraticMovement

/-! Apply the regular-array theorem to the generators and extend it by continuity to the closed span. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Quad
open Overlaps Tensor

variable {V W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {x y : ∀ i, W i → Vec (I i)}

open Subthree.Frob.Quad.Partition Ent.Normal
variable {ν : ∀ i, Weights (V i)} {R : ∀ i, W i → V i → ℝ}
  {r : ℕ → ℝ} {u δ c p a H D B C ε : ℝ} {k l : ℕ}
  {z : ∀ i, V i → Vec (I i)}
  {X : Seq (Mats V (IJ I))} {M : Multiplier W V}

variable [∀ i, DecidableEq (I i)]

theorem Movement.carries (h : Movement μ ν R n) (hn : Tendsto n U atTop)
    (hm : ∀ᶠ i in U, M.T i = encode (μ i) (ν i) (R i)) :
    ∀ x ∈ Support.span (family ν I n), (M.left (IJ I)).lift x ∈ Support.span (family μ I n) := by
  apply Multiplier.carries
  rintro Y ⟨y,⟨k,C,hy⟩,he⟩
  let z (i : ℕ) := scaleDown (n i) (y i)
  have hx : ∀ᶠ i in U, Y.vector.val i = features (ν i) (z i) (z i) := by
    filter_upwards [hy] with i hi
    change (√(n i:ℝ))⁻¹ • Y.T i = _
    rw [he,matrix,← display_features _ (z i),← scaled_features _ (z i) hi.power,
      show scaleUp (n i) (z i) = y i from down_up hi.power _]
  have hc : 1 ≤ C := hy.exists.choose_spec.one
  exact h.regular hn hm hx hc (by positivity : 0 ≤ (C^2*2)^2)
    (hy.mono fun i hi => ⟨hi.fit,down_support hi.support⟩)

omit [∀ i, DecidableEq (I i)] in
theorem transpose_encode (μ : ∀ i, Weights (W i)) (ν : ∀ i, Weights (V i))
    (R : ∀ i, W i → V i → ℝ) (i : ℕ) :
    (encode (μ i) (ν i) (R i))ᵀ = encode (ν i) (μ i) (Weighted.flip (R i)) := by
  ext x y
  simp only [encode,Matrix.transpose_apply,Matrix.of_apply,Weighted.flip,mul_comm (√((μ i).mass y))]

end Quad
end Subthree.Frob
