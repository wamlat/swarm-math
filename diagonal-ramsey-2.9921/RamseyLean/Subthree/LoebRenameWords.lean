import Subthree.RootedEmptyPath

/-! Every indexing by a finite set has the same conditional moment and recursion as its numbered word. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}
open ProbabilityTheory
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {f : Ω → ℝ}
open scoped RealInnerProductSpace
variable {ι κ : Type} [Countable ι] [Countable κ]
variable {I : ℕ → Type} [∀ i, Fintype (I i)] {J : Type}
  {X Z : Side μ I J} [Fintype A] [DecidableEq A]
variable {H : J → Ω → ℝ}
variable {hp : Monotone p} {z : Types p}

omit [MeasurableSpace Ω] [DecidableEq A] [StandardBorelSpace Ω] [Nonempty Ω] in
lemma monomial_rename (e : A ≃ B) [Fintype B] {s : A → J} {t : B → J}
    (h : ∀ a, t (e a) = s a) : monomial H t = monomial H s := by
  funext ω
  exact (Fintype.prod_equiv e _ _ fun a => by rw [h]).symm

theorem Valid.recursion (h : Valid X Z hp Y H z) (s : A → J) (a : A) :
    Integrable (monomial H s) (kernel μ p Y z) ∧
    (∫ ω, monomial H s ω ∂kernel μ p Y z) =
      (path μ hp).atLimit (momentCell (X.take s) (Z.take s)) z ∧
    Identity (path μ hp) (X.take s) (Z.take s) a z := by
  let e := Fintype.equivFin A
  let t := s ∘ e.symm
  have ht : ∀ a, t (e a) = s a := by simp [t]
  obtain ⟨hi,hm,hr⟩ := h _ t (e a)
  rw [monomial_rename e ht] at hi hm
  rw [moment_rename X Z ht] at hm
  exact ⟨hi,hm,identity_rename X Z _ _ ht a hr⟩

end Subthree.Frob.Loeb
