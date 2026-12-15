import Subthree.LoebSquareBest

/-! A finite list of selected Gaussian entries with arbitrary signed weights and offset. -/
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

structure SquareBlock (J : Type) where
  A : Type
  [fin : Fintype A]
  s : A → J
  c : A → ℝ
  b : ℝ

attribute [instance] SquareBlock.fin

variable (H : J → Ω → ℝ) (D : SquareBlock J)

abbrev SquareBlock.entries := fun i => H (D.s i)

def SquareBlock.estimate := signedSquares (D.entries H) D.c D.b

def SquareBlock.turn (M : Matrix D.A D.A ℝ) := rotated (D.entries H) M

omit [MeasurableSpace Ω] in
lemma SquareBlock.form (Z : Bool → Ω → ℝ) (M : Matrix D.A D.A ℝ) (i : D.A) :
    Form (Sum.elim Z H) (D.turn H M i) :=
  ⟨D.A, D.fin,fun j => M j i,fun j => Sum.inr (D.s j),rfl⟩

variable {H}

omit [IsProbabilityMeasure ν] in
lemma SquareBlock.orth (h : Family ν (Sum.elim Z H))
    (ho : ∀ j i, (∫ ω, Z j ω * H i ω ∂ν) = 0)
    (M : Matrix D.A D.A ℝ) (j : Bool) (i : D.A) :
    (∫ ω, Z j ω * D.turn H M i ω ∂ν) = 0 := by
  have hl : ∀ k, MemLp (D.entries H k) 2 ν := fun k => h.lp (.inr (D.s k))
  have hz : MemLp (Z j) 2 ν := h.lp (.inl j)
  simp_rw [mul_comm (Z j _)]
  rw [turn,rotated,linear_cov_left hl hz]
  exact sum_eq_zero fun k _ => by
    simp_rw [mul_comm _ (Z j _)]
    rw [entries,id_eq,ho,mul_zero]

end Subthree.Frob.Loeb
