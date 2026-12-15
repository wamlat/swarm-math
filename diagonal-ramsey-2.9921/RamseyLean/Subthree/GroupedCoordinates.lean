import Subthree.GroupedAlignment

/-! The two coordinate embeddings act separately on the two sides of every aligned split. -/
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

namespace Grouping
open Slots Coupling
open scoped Classical
variable {A B C₀ D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C₀] [DecidableEq C₀] [Fintype D] [DecidableEq D]
  {f : W → ℝ} {F G : ℕ → ℝ} {H M d r₀ ε δ : ℝ}

open Padded (slot slot_norm slot_bound)
open Localize (padRows pad_read pad_energy pad_envelope)
variable {E H₀ : Type} [Fintype E] [DecidableEq E] [Fintype H₀] [DecidableEq H₀]
  {g : B ⊕ C₀ ≃ A} {z : Vec (A → I)}

open Localize.Fork (joinInput same_size same_op identity_op)
open Quad (kron kron_op)

variable {u : D ⊕ H₀ ≃ Block B} {e : D ⊕ E ≃ B} {q : Unit ⊕ E ≃ H₀}

omit [Fintype I] [Fintype A] [Fintype B] [Fintype C₀] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C₀] [DecidableEq D] [DecidableEq E]
    [DecidableEq H₀] [Fintype H₀] in
lemma Aligned.read (h : Aligned u e q) (g : B ⊕ C₀ ≃ A)
    (i : D → I) (j : E → I) (k : C₀ → I) :
    glue u (Ground C₀ I) (firstKey D C₀ I i,lastKeys q C₀ I (j,k)) =
      code g I (glue g I (glue e I (i,j),k)) := by
  funext a
  obtain ⟨d|l,rfl⟩ := u.surjective a
  · rw [glue_left,h.first]
    change (Sum.inl (i d) : Ground C₀ I) = Sum.inl (glue g I (glue e I (i,j),k) (g (.inl (e (.inl d)))))
    rw [glue_left,glue_left]
  rw [glue_right]
  obtain ⟨⟨⟩|r,rfl⟩ := q.surjective l
  · rw [h.last]
    change glue q _ (fun _ => Sum.inr k,firstKey E C₀ I j) (q (.inl ())) =
      Sum.inr (fun t => glue g I (glue e I (i,j),k) (g (.inr t)))
    rw [glue_left]
    simp only [glue_right]
  rw [h.other]
  change glue q _ (fun _ => Sum.inr k,firstKey E C₀ I j) (q (.inr r)) =
    Sum.inl (glue g I (glue e I (i,j),k) (g (.inl (e (.inr r)))))
  rw [glue_right,glue_left,glue_right]
  rfl

end Grouping

end Residual

end Subthree.Frob
