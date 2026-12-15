import Subthree.LikelihoodFibers

/-! A perfect matching is exactly a fixed-point-free involution of the finite slot set. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open MeasureTheory ProbabilityTheory Regular
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {n d k : ℕ}
open Wick
variable {f : A → A}

omit [Fintype A] in
lemma side_ne {u : A → ℕ} (hu : Function.Injective u) (hf : ∀ a, f a ≠ a) (a : A) :
    u a < u (f a) ∨ u (f a) < u a :=
  lt_or_gt_of_ne (fun h => hf a (hu h.symm))

def slotNumber (a : A) : ℕ := (Fintype.equivFin A a).val

lemma slot_inj : Function.Injective (slotNumber (A := A)) :=
  Fin.val_injective.comp (Fintype.equivFin A).injective

abbrev Starts (f : A → A) := {a // slotNumber a < slotNumber (f a)}

def orient (f : A → A) (p : Bool × Starts f) :=
  if p.1 then f p.2.val else p.2.val

lemma orient_surj (hf : ∀ a, f a ≠ a) (hh : ∀ a, f (f a) = a) :
    Function.Surjective (orient f) := by
  intro a
  rcases side_ne slot_inj hf a with h|h
  · exact ⟨(false,⟨a,h⟩),rfl⟩
  exact ⟨(true,⟨f a,by rw [hh]; exact h⟩),hh a⟩

lemma orient_inj (hh : ∀ a, f (f a) = a) : Function.Injective (orient f) := by
  have hx (a b : Starts f) (h : a.val = f b.val) : False := by
    have ha := a.property
    rw [h,hh] at ha
    exact (not_lt.mpr ha.le) b.property
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  cases i <;> cases j
  · exact Prod.ext rfl (Subtype.ext h)
  · exact (hx a b h).elim
  · exact (hx b a h.symm).elim
  exact Prod.ext rfl (Subtype.ext ((show Function.Involutive f from hh).injective h))

end Subthree.Frob.Residual.Retain
