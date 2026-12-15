import Subthree.FourFlatten

/-! All generating four-slot products have at most linear trace
error under flattening. The two weights are ordered by the layout. -/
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

omit [∀ i, DecidableEq (I i)] in
lemma ordered_read (h : HasMoments μ x)
    (e : Bool × D ≃ Four) (f : D → Mask W) (u : Bool ≃ D)
    {a b c d : Four}
    (hl : Edge (e (false,u false)) (e (true,u false)) a b)
    (hr : Edge (e (false,u true)) (e (true,u true)) c d)
    (i : ℕ) (r s : I i × I i) :
    let t := table (I i) (r,s)
    ((flattenFour I).sectionMap (pairedVector h e f)).val i r s =
      covariance μ x (f (u false)) i (t a) (t b) *
      covariance μ x (f (u true)) i (t c) (t d) := by
  intro t
  change (pairedVector h e f).val i t () = _
  rw [paired_read h e f u]
  exact congrArg₂ (· * ·) (edge_read t _ (cov_symm _) hl) (edge_read t _ (cov_symm _) hr)

theorem Family.four_term (hx : Family μ n x)
    (e : Bool × D ≃ Four) (f : D → Mask W) :
    ((flattenFour I).sectionMap (pairedVector hx.moments e f)).val ∈
      linearError n (algebra μ I n) := by
  obtain ⟨u,hu⟩ := order_pairs e
  let M := covariance μ x (f (u false))
  let N := covariance μ x (f (u true))
  let Z := ((flattenFour I).sectionMap (pairedVector hx.moments e f)).val
  change Z ∈ _
  rcases hu with ⟨hl,hr⟩|⟨hl,hr⟩|⟨hl,hr⟩
  · have he : Z = fun i => withinPair (M i) (N i) := by
      funext i
      ext ⟨a,b⟩ ⟨c,d⟩
      rw [within_entry]
      exact ordered_read hx.moments e f u hl hr i (a,b) (c,d)
    rw [he]
    exact hx.within _ _
  · have he : Z = fun i => kron (M i) (N i) := by
      funext i
      ext j k
      exact ordered_read hx.moments e f u hl hr i j k
    rw [he]
    exact exact_term (hx.crossed _ _)
  have he : Z = fun i => kron (M i) (N i) * swap (I i) := by
    funext i
    ext j ⟨c,d⟩
    rw [mul_swap]
    exact ordered_read hx.moments e f u hl hr i j (c,d)
  rw [he]
  exact exact_term (hx.crossed_swap _ _)

end Quad
end Subthree.Frob
