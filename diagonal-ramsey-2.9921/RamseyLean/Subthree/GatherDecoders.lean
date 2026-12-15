import Subthree.ExtractCoordinates

/-! Decode all proper blocks from a single centered vector. -/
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

abbrev CutIndex (A : Type) [Fintype A] [DecidableEq A] :=
  ↥(cuts (univ : Finset A))

variable {U : CutIndex A → Type} [∀ i, Fintype (U i)]
  {z : ∀ i, W → Vec (U i)}
  {E : ∀ i : CutIndex A, Matrix (Key i.val I) (U i) ℝ}

def decoders (E : ∀ i : CutIndex A, Matrix (Key i.val I) (U i) ℝ) (B : Finset A) :
    Matrix (Key B I) (Σ i, U i) ℝ :=
  if hb : B ∈ cuts univ then E ⟨B,hb⟩ * extractPart U ⟨B,hb⟩ else 0

omit [Nonempty I] [Fintype W] in
lemma gather_encodes (he : ∀ i j, t i ∅ = t j ∅) (hf : ∀ i j, t i univ = t j univ)
    (ho : ∀ i, Op (E i) (discount L₀ i.val))
    (hd : ∀ i, ∀ j k, t j i.val - t k i.val = E i * (z i j-z i k)) :
    Encodes t (gather z) (decoders E) (discount L₀) := by
  refine ⟨he,hf,fun _ _ => discount_nonneg _ _,?_,?_⟩
  · intro B hb
    rw [decoders,dite_eq_left hb]
    exact Op.weaken (Op.trans (ho ⟨B,hb⟩) (discount_nonneg _ _) (extract_op U _))
      (mul_one _).le
  · intro B hb i j
    rw [decoders,dite_eq_left hb,Matrix.mul_assoc,extract_delta]
    exact hd ⟨B,hb⟩ i j

end Slots

end Subthree.Frob
