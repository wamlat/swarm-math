import Subthree.IntactGram

/-! Doubling a map gives a tensor on two copies of the inputs. Each matrix cut is a contraction of the corresponding three-index arrays. -/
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

def doubled (Z : Matrix I (A → I) ℝ) : Vec (A ⊕ A → I) :=
  Tensor.vec fun t => (Zᵀ*Z) (t ∘ Sum.inl) (t ∘ Sum.inr)

omit [Nonempty I] [Fintype A] [DecidableEq A] in
lemma doubled_flat (Z : Matrix I (A → I) ℝ) :
    flat (joinInput A A I) (doubled Z) = Zᵀ * Z := rfl

omit [Nonempty I] in
lemma doubled_size (Z : Matrix I (A → I) ℝ) : ‖doubled Z‖ = ‖Zᵀ*Z‖ := by
  rw [← flat_norm (joinInput A A I),doubled_flat]

def triad (Z : Matrix I (A → I) ℝ) (P : Finset A) (i : Key P I) (j : Key Pᶜ I) (k : I) :=
  Z k (whole P I (i,j))

lemma doubled_cut (Z : Matrix I (A → I) ℝ) (h : P.disjSum Q = R₀)
    (u : Key P I × Key Q I) (v : Key Pᶜ I × Key Qᶜ I) :
    cut R₀ (doubled Z) (jointKeys h I u) (jointKeys (joint_compl h) I v) =
      bond (triad Z P) (triad Z Q) u v := by
  obtain ⟨i,j⟩ := u
  obtain ⟨l,m⟩ := v
  rw [cut,flat,Matrix.of_apply,joint_whole]
  rfl

end Trim

end Residual

end Subthree.Frob
