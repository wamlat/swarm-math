import Subthree.LoebSquareBlock

/-! Keep the two rotated blocks and the original Gaussian pair on their common probability space. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}
variable [IsProbabilityMeasure ν] {F : ℕ → Ω → ℝ} {q : ℝ}
variable {H : J → Ω → ℝ} {Z Q : Bool → Ω → ℝ}

omit [MeasurableSpace Ω] in
lemma form_self {K : Type} (H : K → Ω → ℝ) (i : K) : Form H (H i) := by
  refine ⟨Unit, inferInstance, fun _ => 1,fun _ => i,?_⟩
  funext ω
  simp [linear]

omit [IsProbabilityMeasure ν] in
theorem square_join (h : Family ν (Sum.elim Z H))
    (ho : ∀ j i, (∫ ω, Z j ω * H i ω ∂ν) = 0)
    (D : Bool → SquareBlock J) (M : ∀ j, Matrix (D j).A (D j).A ℝ) :
    ∃ L : SquarePair ν Z, ∀ j, L.coord j = centeredSquares ν ((D j).turn H (M j)) := by
  let H' := Sum.elim Z (Sum.elim ((D true).turn H (M true)) ((D false).turn H (M false)))
  have hf : Family ν H' := by
    apply h.forms
    rintro (j|i|i)
    · exact form_self (Sum.elim Z H) (.inl j)
    · exact (D true).form H Z (M true) i
    exact (D false).form H Z (M false) i
  let L : SquarePair ν Z := {
    J := Bool ⊕ (D true).A ⊕ (D false).A
    H := H'
    family := hf
    u := Sum.inl
    read := fun _ => rfl
    A := (D true).A
    B := (D false).A
    s := fun i => .inr (.inl i)
    t := fun i => .inr (.inr i)
    left := (D true).orth h ho (M true)
    right := (D false).orth h ho (M false)
    a := 0
    b := 0 }
  exact ⟨L,fun j => by cases j <;> rfl⟩

end Subthree.Frob.Loeb
