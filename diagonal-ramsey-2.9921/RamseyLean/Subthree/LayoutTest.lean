import Subthree.GramLayouts

/-! Every flattened pairing on four slots annihilates tests orthogonal to both bounded operators and separate functions. -/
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

variable [∀ i, DecidableEq (I i)]

variable {D : Type} [Fintype D] [DecidableEq D]

lemma Family.kill_layout (hx : Family μ n x) (hn : Tendsto n U atTop)
    (z : Space (Mats (IJ I) (IJ I))) (hz : Test n z) (e : Bool × D ≃ Four) (f : D → Mask W) :
    ⟪(flattenFour I).lift (image (pairedVector hx.moments e f)),z⟫ = 0 := by
  rw [Maps.lift_image]
  obtain ⟨u,hu⟩ := order_pairs e
  let M := covariance μ x (f (u false))
  let N := covariance μ x (f (u true))
  let Z := ((flattenFour I).sectionMap (pairedVector hx.moments e f))
  change ⟪image Z,z⟫ = 0
  rcases hu with ⟨hl,hr⟩|⟨hl,hr⟩|⟨hl,hr⟩
  · have he : Z.val = fun i => withinPair (M i) (N i) := by
      funext i
      ext ⟨a,b⟩ ⟨c,d⟩
      rw [within_entry]
      exact ordered_read hx.moments e f u hl hr i (a,b) (c,d)
    rw [within_rank hx.moments _ _ Z he]
    exact hz.rank _ _
  · have he : Z.val = fun i => kron (M i) (N i) := by
      funext i
      ext j k
      exact ordered_read hx.moments e f u hl hr i j k
    apply hz.kill_ops
    apply scaled_ops (F := algebra μ I n) hn
    rw [he]
    exact hx.crossed _ _
  have he : Z.val = fun i => kron (M i) (N i) * swap (I i) := by
    funext i
    ext j ⟨c,d⟩
    rw [mul_swap]
    exact ordered_read hx.moments e f u hl hr i j (c,d)
  apply hz.kill_ops
  apply scaled_ops (F := algebra μ I n) hn
  rw [he]
  exact hx.crossed_swap _ _

end Quad
end Subthree.Frob
