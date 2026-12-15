import Subthree.DoubledForm

/-! The average squared output is exactly the pairing of the doubled tensor with repeated input rows. -/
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

open Coupling Observe
variable {p : A} {U₀ D₀ : Finset (Rest p)} {F : ℕ → ℝ} {X : A → W → Vec I}
  {L₀ τ H₀ : ℝ}

open Localize.Fork (jointKeys joint_whole joint_compl joinInput empty_unique noKeys)
variable {Z : Matrix I (A → I) ℝ} {P Q : Finset A} {R₀ : Finset (A ⊕ A)}
  {Y : A → W → Vec I}

omit [Nonempty I] in
lemma doubled_test (Z : Matrix I (A → I) ℝ) (v : A → Vec I) :
    ⟪doubled Z,word (Sum.elim v v)⟫ = ‖Z * word v‖^2 := by
  rw [word_split (Equiv.refl (A ⊕ A)),box_test]
  change ⟪Zᵀ * Z * word v,word v⟫ = _
  rw [Matrix.mul_assoc,move_left,Matrix.transpose_transpose,real_inner_self_eq_norm_sq]

omit [Nonempty I] in
lemma doubled_energy (μ : Weights W) (Z : Matrix I (A → I) ℝ) (Y : A → W → Vec I) :
    ⟪doubled Z,averageWord μ (Sum.elim Y Y)⟫ = energy μ (evaluate Z Y) := by
  rw [averageWord,mean_test,energy]
  congr 1
  funext w
  rw [show (fun i => Sum.elim Y Y i w) =
    Sum.elim (fun i => Y i w) (fun i => Y i w) from by funext i; cases i <;> rfl]
  exact doubled_test Z _

omit [Nonempty I] [Fintype A] [DecidableEq A] in
lemma Rows.double (h : Rows μ X p n a c C F) :
    Rows μ (Sum.elim X X) (.inl p) n a c C F := by
  refine ⟨h.source,?_,?_⟩
  · rintro (i|i) <;> exact h.moment i
  rintro (i|i) <;> exact h.size i

omit [Nonempty I] [Fintype A] [DecidableEq A] in
lemma Rows.restrict {u : A} (h : Rows μ X p n a c C F) (hu : p ≠ u) :
    Rows μ (fun j : Rest u => X j.val) ⟨p,hu⟩ n a c C F :=
  ⟨h.source,fun j => h.moment j.val,fun j => h.size j.val⟩

end Trim

end Residual

end Subthree.Frob
