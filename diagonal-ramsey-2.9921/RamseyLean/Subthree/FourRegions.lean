import Subthree.PreservedCut

/-! Partition the two cuts into their common part, two differences and the outside region. -/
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

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)

open Slots
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty I]
  {S T B C₀ D E : Finset A} {z y : Vec (A → I)}
  {d q t ε δ : ℝ}

omit [Fintype A] in
lemma inside_join (S T : Finset A) : Together (S ∩ T) (S \ T) S := by
  constructor
  · exact disjoint_left.mpr fun _ hs ht => (mem_sdiff.mp ht).2 (mem_inter.mp hs).2
  ext i
  rw [mem_union,mem_inter,Finset.mem_sdiff]
  tauto

lemma outside_join (S T : Finset A) : Together (T \ S) (S ∪ T)ᶜ Sᶜ := by
  constructor
  · exact disjoint_left.mpr fun _ hs ht =>
      mem_compl.mp ht (mem_union_right _ (Finset.mem_sdiff.mp hs).1)
  ext i
  rw [mem_union,Finset.mem_sdiff,mem_compl,mem_union,mem_compl]
  tauto

lemma Deletion.cross (h : Deletion S z y a) (ha : 0 < a)
    (hb : 0 ≤ b) (hu : Op (cut (S \ T) z) b) (hl : Op (cut (T \ S) z) b) :
    Op (cut T (z-y)) (b*(a⁻¹*b)) := by
  have h₃ : Together (S ∩ T) (T \ S) T := by rw [inter_comm]; exact inside_join T S
  have h₄ : Together (S \ T) (S ∪ T)ᶜ Tᶜ := by rw [union_comm]; exact outside_join T S
  obtain ⟨R,hr,he⟩ := h.factor
  intro _ _ X
  exact crossed_deletion (inside_join S T) (outside_join S T) h₃ h₄ hr he hb
    (inv_pos.mpr ha).le hu hl X

end Trim

end Residual

end Subthree.Frob
