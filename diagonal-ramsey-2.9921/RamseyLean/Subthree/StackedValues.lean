import Subthree.GroupedPositions

/-! Evaluate the tensor product of the padded ordinary and grouped rows at an original coordinate. -/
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

omit [Fintype W] in
lemma pad_at {e : I ↪ J} [DecidableEq J] (x : W → Vec I) (w : W) (i : I) :
    padRows e x w (e i) () = x w i () := by
  rw [← Padded.sample e (padRows e x w) i (),pad_read]

omit [Fintype W] in
lemma pad_size {e : I ↪ J} [DecidableEq J] (x : W → Vec I) (w : W) :
    ‖padRows e x w‖ = ‖x w‖ := slot_norm _ _

variable [DecidableEq I]

def stacked (B : Type) (x : W → Vec I) (y : W → Vec (C₀ → I)) :
    Block B → W → Vec (Ground C₀ I) :=
  Sum.elim (fun _ => padRows Function.Embedding.inl x)
    (fun _ => padRows Function.Embedding.inr y)

omit [Fintype W] [DecidableEq B] [Fintype A] [DecidableEq A] in
lemma stacked_value (x : W → Vec I) (y : W → Vec (C₀ → I)) (w : W)
    (g : B ⊕ C₀ ≃ A) (t : A → I) :
    word (fun j => stacked B x y j w) (code g I t) () =
      box (glue g I) (word (fun _ : B => x w)) (y w) t () := by
  rw [word,Tensor.vec,Matrix.of_apply,Fintype.prod_sum_type]
  simp only [Fintype.prod_unique]
  change (∏ j : B, padRows (Function.Embedding.inl : I ↪ Ground C₀ I) x w
    (Sum.inl (t (g (.inl j)))) ()) *
    padRows (Function.Embedding.inr : (C₀ → I) ↪ Ground C₀ I) y w
      (Sum.inr (fun l => t (g (.inr l)))) () = _
  rw [box,Tensor.vec,Matrix.of_apply]
  apply congrArg₂ (· * ·)
  · exact prod_congr rfl fun j _ => pad_at (e := (Function.Embedding.inl : I ↪ Ground C₀ I))
      x w (t (g (.inl j)))
  exact pad_at (e := (Function.Embedding.inr : (C₀ → I) ↪ Ground C₀ I))
    y w (fun l => t (g (.inr l)))

end Grouping

end Residual

end Subthree.Frob
