import Subthree.DoubledArray

/-! All three orientations of a branch are the original map or its slices, up to a change of indices. -/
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

omit [Fintype I] in
lemma triad_leg (Z : Matrix I (A → I) ℝ) (P : Finset A) :
    leg (triad Z P) = slice Z P := rfl

def twiceKey (P : Finset A) (I : Type) : I × Key (Pᶜ)ᶜ I ≃ I × Key P I :=
  Equiv.prodCongr (Equiv.refl I) (castKeys (compl_compl P) I)

omit [Fintype I] in
lemma triad_reverse (Z : Matrix I (A → I) ℝ) (P : Finset A)
    (i : I × Key (Pᶜ)ᶜ I) (j : Key Pᶜ I) :
    leg (reverseLeg (triad Z P)) (twiceKey P I i) (Equiv.refl _ j) = slice Z Pᶜ i j := by
  obtain ⟨k,u⟩ := i
  let t := whole Pᶜ I (j,u)
  have he : u = pick (Pᶜ)ᶜ t := (whole_right _ _ _).symm
  have hf : j = pick Pᶜ t := (whole_left _ _ _).symm
  rw [he,hf,slice_pick]
  change Z k (whole P I (castKeys (compl_compl P) I (pick (Pᶜ)ᶜ t),pick Pᶜ t)) = Z k t
  rw [cast_pick,whole_pick]

lemma triad_base (P : Finset A) (h : Op Z b) : Op (baseLeg (triad Z P)) b := by
  intro _ _ X
  refine same_op (Equiv.refl _) (whole P I).symm ?_ h X
  intro i u
  change Z i (whole P I ((whole P I).symm u)) = Z i u
  rw [Equiv.apply_symm_apply]

lemma triad_op (h : Op (slice Z Pᶜ) b) :
    Op (leg (reverseLeg (triad Z P))) b := by
  intro _ _ X
  exact same_op _ _ (triad_reverse Z P) h X

end Trim

end Residual

end Subthree.Frob
