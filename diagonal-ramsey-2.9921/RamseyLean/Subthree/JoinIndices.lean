import Subthree.CutSymmetry

/-! Reassociate the two smaller sides of a crossing with the remaining coordinates. -/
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

def Together (S T R : Finset A) := Disjoint S T ∧ S ∪ T = R

variable {R₀ : Finset A}

omit [Fintype A] in
lemma Together.swap (h : Together S T R₀) : Together T S R₀ :=
  ⟨h.1.symm,(union_comm _ _).trans h.2⟩

lemma Together.out (h : Together S T R₀) : Together R₀ᶜ T Sᶜ :=
  ⟨rest_disjoint h.2,rest_union h.1 h.2⟩

lemma Together.across (h : Together S T R₀ᶜ) : Together R₀ T Sᶜ := by
  have hu := h.out
  rwa [compl_compl] at hu

def Together.join (h : Together S T R₀) (I : Type) [Nonempty I] :=
  joinKeys h.1 h.2 I

omit [Fintype I] [Fintype A] in
lemma Together.read (h : Together S T R₀) (x : A → I) :
    h.join I (pick S x,pick T x) = pick R₀ x := join_pick h.1 h.2 x

omit [Fintype I] [Fintype A] in
lemma Together.split (h : Together S T R₀) (x : A → I) :
    (h.join I).symm (pick R₀ x) = (pick S x,pick T x) := by
  rw [← h.read x,Equiv.symm_apply_apply]

end Trim

end Residual

end Subthree.Frob
