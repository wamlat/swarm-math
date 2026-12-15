import Subthree.RefinedSplit

/-! Remove the distinguished grouped slot from one side of a split. The other labels then give a split of the ordinary slots alone. -/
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

structure Aligned (u : D ⊕ H₀ ≃ Block B) (e : D ⊕ E ≃ B) (q : Unit ⊕ E ≃ H₀) : Prop where
  first : ∀ j, u (.inl j) = .inl (e (.inl j))
  other : ∀ j, u (.inr (q (.inr j))) = .inl (e (.inr j))
  last : u (.inr (q (.inl ()))) = .inr ()

omit [DecidableEq B] [DecidableEq D] [Fintype B] [Fintype D] [Fintype H₀] in
lemma align {l : H₀} (hl : u (.inr l) = .inr ()) :
    ∃ e : D ⊕ Rest l ≃ B, Aligned u e (singleIndex l) := by
  have hh : ∀ j : Unit, (Equiv.sumComm Unit B) (.inl j) = u (.inr (singleIndex l (.inl j))) :=
    fun _ => hl.symm
  obtain ⟨e,he,hf⟩ := Tensor.exchange _ _ _ hh
  exact ⟨e,fun j => (he j).symm,fun j => (hf j).symm,hl⟩

def firstKey (D C I : Type) : (D → I) ↪ (D → Ground C I) where
  toFun t := fun j => Sum.inl (t j)
  inj' := fun _ _ h => funext fun j => Sum.inl.inj (congrFun h j)

def lastKeys (q : Unit ⊕ E ≃ H₀) (C I : Type) :
    (E → I) × (C → I) ↪ (H₀ → Ground C I) where
  toFun t := glue q _ (fun _ => .inr t.2,firstKey _ _ _ t.1)
  inj' := by
    intro s t h
    have ht := (glue q _).injective h
    exact Prod.ext ((firstKey E C I).injective (congrArg Prod.snd ht))
      (Sum.inr.inj (congrFun (congrArg Prod.fst ht) ()))

end Grouping

end Residual

end Subthree.Frob
