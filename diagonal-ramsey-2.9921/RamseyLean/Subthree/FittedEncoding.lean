import Subthree.GatherDecoders

/-! The full collection of proper blocks admits one common encoding with explicit dimension and energy bounds. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

open Tensor Coupling Overlaps Observe Residual

variable {A W I J K : Type} [Fintype A] [DecidableEq A] [Fintype W] [Fintype I]
  [Nonempty I] [Fintype J] [Fintype K] {μ : Weights W} {t u v : W → Table A I}
  {Z : Matrix J (A → I) ℝ} {B C D S : Finset A} {R T : Finset (Finset A)}
  {a b c d H N L₀ : ℝ} {G F : ℕ → ℝ} {r : ℕ}

variable (h : Initial μ t Z N L₀ a F) (hu : Fitted μ t u Z (allBlocks A) N L₀ d G)

def gatherPrice (A : Type) [Fintype A] [DecidableEq A] (d : ℝ) :=
  (Fintype.card (CutIndex A):ℝ)*d

def JointCode (μ : Weights W) (t : W → Table A I) (N L₀ H : ℝ) :=
  ∃ (K : Type) (_ : Fintype K) (z : W → Vec K) (E : ∀ B : Finset A, Matrix (Key B I) K ℝ),
    Encodes t z E (discount L₀) ∧ Centered μ z ∧
    (Fintype.card K:ℝ) ≤ H*N^2*L₀^6 ∧ energy μ z ≤ H*N

include h hu in
theorem Fitted.encode (hm : (univ : Finset A).Nonempty) :
    JointCode μ u N L₀ (gatherPrice A d) := by
  have hh (i : CutIndex A) := hu.code i.property
  unfold Code at hh
  choose U hU z E hv using hh
  refine ⟨Σ i, U i,inferInstance,gather z,decoders E,?_,?_,?_,?_⟩
  · exact gather_encodes (Fitted.empty h hu) (hu.full hm) (fun i => (hv i).2.2.2.1)
      (fun i => (hv i).2.2.2.2)
  · exact gather_centered fun i => (hv i).1
  · exact gather_size fun i => (hv i).2.2.1
  · exact gather_budget fun i => (hv i).2.1

end Slots

end Subthree.Frob
