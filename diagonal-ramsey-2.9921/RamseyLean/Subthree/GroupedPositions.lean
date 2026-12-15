import Subthree.ExtensionByNorm

/-! Encode all coordinates in one half of the split as a single last coordinate. Each other coordinate is extended into the first summand. -/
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

abbrev Ground (C I : Type) := I ⊕ (C → I)

abbrev Block (B : Type) := B ⊕ Unit

def code (g : B ⊕ C₀ ≃ A) (I : Type) : (A → I) ↪ (Block B → Ground C₀ I) where
  toFun t := Sum.elim (fun j => .inl (t (g (.inl j))))
    (fun _ => .inr (fun l => t (g (.inr l))))
  inj' := by
    intro t s h
    funext i
    obtain ⟨j|l,rfl⟩ := g.surjective i
    · exact Sum.inl.inj (congrFun h (.inl j))
    exact congrFun (Sum.inr.inj (congrFun h (.inr ()))) l

variable [DecidableEq I]

def pack (g : B ⊕ C₀ ≃ A) (z : Vec (A → I)) : Vec (Block B → Ground C₀ I) :=
  (slot (code g I))ᵀ * z

lemma pack_norm (g : B ⊕ C₀ ≃ A) (z : Vec (A → I)) : ‖pack g z‖ = ‖z‖ :=
  slot_norm _ _

lemma pack_read (g : B ⊕ C₀ ≃ A) (z : Vec (A → I)) (t : A → I) :
    pack g z (code g I t) () = z t () := by
  have he : slot (code g I) * pack g z = z := by
    rw [pack,← Matrix.mul_assoc,Padded.cancel,Matrix.one_mul]
  rw [← Padded.sample (code g I) (pack g z) t (),he]

end Grouping

end Residual

end Subthree.Frob
