import Subthree.TruncationLimit

/-! Distinguish one slot as the output. Testing the full moment is the row signal of this multilinear form. -/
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

def expose (p : A) (I : Type) : I × (Rest p → I) ≃ (A → I) :=
  (Equiv.prodCongr (Equiv.funUnique Unit I).symm (Equiv.refl _)).trans (glue (singleIndex p) I)

omit [Fintype I] [Nonempty I] [Fintype A] in
lemma expose_symm (p : A) (t : A → I) :
    (expose p I).symm t = (t p,fun j => t j.val) := rfl

def face (p : A) (z : Vec (A → I)) := flat (expose p I) z

omit [Fintype I] [Nonempty I] [Fintype A] in
lemma face_at (p : A) (z : Vec (A → I)) (t : A → I) :
    face p z (t p) (fun j => t j.val) = z t () := by
  rw [face,flat,Matrix.of_apply,← expose_symm,Equiv.apply_symm_apply]

omit [Fintype I] [Nonempty I] in
lemma expose_word (p : A) (x : A → Vec I) :
    word x = box (expose p I) (x p) (word fun j => x j.val) := by
  ext t
  exact Fintype.prod_eq_mul_prod_subtype_ne (fun j => x j (t j) ()) p

def averageWord (μ : Weights W) (X : A → W → Vec I) :=
  meanVec μ fun w => word (fun j => X j w)

omit [Nonempty I] in
lemma face_signal (p : A) (z : Vec (A → I)) (μ : Weights W) (X : A → W → Vec I) :
    ⟪z,averageWord μ X⟫ =
      rowSignal μ (X p) (evaluate (face p z) (fun j => X j.val)) := by
  rw [averageWord,mean_test,rowSignal]
  congr 1
  funext w
  rw [expose_word p,box_test,real_inner_comm]
  rfl

end Trim

end Residual

end Subthree.Frob
