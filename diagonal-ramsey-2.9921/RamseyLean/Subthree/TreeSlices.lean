import Subthree.BinaryTensor

/-! Each flattening of the full tensor is obtained by joining the induced flattenings of its two branches. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}


variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}
  {U H : Type} [Fintype U] [Fintype H]

namespace Fork
open Coupling Slots
open Quad (kron flatten kron_op)
open scoped Classical
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {P : Finset A} {Q : Finset B} {S : Finset (A ⊕ B)}

variable [Nonempty H]
  {T₀ : Matrix I (J × K) ℝ} {L₀ : Matrix J (A → H) ℝ} {R₁ : Matrix K (B → H) ℝ}
  {X : A → W → Vec H} {Y : B → W → Vec H}

omit [Fintype I] [Fintype H] in
lemma tree_slice (h : P.disjSum Q = S) (T : Matrix I (J × K) ℝ)
    (L : Matrix J (A → H) ℝ) (R : Matrix K (B → H) ℝ)
    (p : I × Key Pᶜ H × Key Qᶜ H) (q : Key P H × Key Q H) :
    slice (tree T L R) S (Equiv.prodCongr (Equiv.refl I) (jointKeys (joint_compl h) H) p)
      (jointKeys h H q) = graft T (slice L P) (slice R Q) p q := by
  obtain ⟨i,s,t⟩ := p
  obtain ⟨u,v⟩ := q
  change tree T L R i (whole S H (jointKeys h H (u,v),jointKeys (joint_compl h) H (s,t))) = _
  rw [joint_whole,tree_entry]
  rfl

lemma tree_op (h : P.disjSum Q = S)
    (hg : Op (graft T₀ (slice L₀ P) (slice R₁ Q)) b) :
    Op (slice (tree T₀ L₀ R₁) S) b :=
  same_op (Equiv.prodCongr (Equiv.refl I) (jointKeys (joint_compl h) H)) (jointKeys h H)
    (tree_slice h T₀ L₀ R₁) hg

end Fork

end Localize

end Residual

end Subthree.Frob
