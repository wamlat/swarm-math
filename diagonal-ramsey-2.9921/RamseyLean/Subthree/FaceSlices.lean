import Subthree.InputSlots

/-! The matrix of a partial contraction is the transpose of a cut, up to index permutations. -/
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

def singletonRead (p : A) (I : Type) : Key {p} I ≃ I where
  toFun f := f ⟨p,mem_singleton_self _⟩
  invFun i := fun _ => i
  left_inv := by
    intro f
    funext i
    exact congrArg f (Subtype.ext (mem_singleton.mp i.property).symm)
  right_inv _ := rfl

def faceKeys (S : Finset (Rest p)) (I : Type) [Nonempty I] :
    Key (promoted S)ᶜ I ≃ I × Key Sᶜ I :=
  (Together.join (promoted_split S) I).symm.trans
    (Equiv.prodCongr (singletonRead p I) (downKey Sᶜ I))

omit [Fintype I] in
lemma faceKeys_pick (S : Finset (Rest p)) (t : A → I) :
    faceKeys S I (pick (promoted S)ᶜ t) = (t p,pick Sᶜ (fun j => t j.val)) := by
  rw [faceKeys,Equiv.trans_apply,Together.split]
  rfl

omit [Fintype I] in
lemma face_slice (S : Finset (Rest p)) (z : Vec (A → I)) (t : A → I) :
    (slice (face p z) S)ᵀ (downKey S I (pick (promoted S) t))
      (faceKeys S I (pick (promoted S)ᶜ t)) = z t () := by
  rw [Matrix.transpose_apply,down_pick,faceKeys_pick,slice_pick,face_at]

lemma face_op (hb : 0 ≤ b) (h : Op (cut (promoted U₀) z) b) :
    Op (slice (face p z) U₀) b := by
  have hg : Op (slice (face p z) U₀)ᵀ b :=
    op_of_cut _ _ (face_slice U₀ z) h
  intro _ _ Z
  simpa only [Matrix.transpose_transpose] using hg.transpose hb Z

end Trim

end Residual

end Subthree.Frob
