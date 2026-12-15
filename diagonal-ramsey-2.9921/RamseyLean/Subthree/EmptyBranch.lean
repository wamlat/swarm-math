import Subthree.TreeSlices

/-! With no active inputs the only column, viewed as a matrix, recovers the original branch map. -/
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

def noKeys (A H : Type) : Key (∅ : Finset A) H :=
  fun i => (notMem_empty i.val i.property).elim

omit [Fintype A] [DecidableEq A] [Fintype H] [Nonempty H] in
lemma empty_unique : Subsingleton (Key (∅ : Finset A) H) :=
  ⟨fun _ _ => funext fun i => (notMem_empty i.val i.property).elim⟩

def outsideEmpty (A H : Type) [Fintype A] [DecidableEq A] [Nonempty H] :
    (A → H) ≃ Key (∅ : Finset A)ᶜ H :=
  Equiv.ofBijective (pick (∅ : Finset A)ᶜ)
    ⟨fun _ _ h => funext fun i => pick_eq.mp h i (by simp),pick_surj _⟩

lemma empty_op (h : Op L₀ b) :
    Op (atColumn (slice L₀ ∅) (noKeys A H)) b := by
  refine same_op (Equiv.refl J) (outsideEmpty A H) ?_ h
  intro j u
  change slice L₀ ∅ (j,pick (∅ : Finset A)ᶜ u) (noKeys A H) = _
  rw [empty_unique.allEq (noKeys A H) (pick ∅ u),slice_pick]

structure Branch (L : Matrix J (A → H) ℝ) (b : ℝ) : Prop where
  whole : Op L b
  piece : ∀ P, P.Nonempty → Op (slice L P) b

end Fork

end Localize

end Residual

end Subthree.Frob
