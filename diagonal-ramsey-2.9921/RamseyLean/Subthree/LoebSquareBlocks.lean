import Subthree.LoebSquareJoin

/-! A joint Gaussian family and signed approximations on finite tested blocks give one common sequence of positive quadratic approximations. -/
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

structure BlockLimits (ν : Measure Ω) (Z Q : Bool → Ω → ℝ) (H : J → Ω → ℝ) : Prop where
  family : Family ν (Sum.elim Z H)
  orth : ∀ j i, (∫ ω, Z j ω * H i ω ∂ν) = 0
  limits : ∃ D : ℕ → Bool → SquareBlock J, ∀ j,
    (∀ n, SquareTests ν ((D n j).entries H) (Q j)) ∧
    Tendsto (fun n => second ν ((D n j).estimate H - Q j)) atTop (𝓝 0)

theorem BlockLimits.approx (h : BlockLimits ν Z Q H)
    (hl : ∀ j, MemLp (Q j) 2 ν) (hz : ∀ j, (∫ ω, Q j ω ∂ν) = 0) :
    QuadraticApprox ν Z Q := by
  obtain ⟨D,hd⟩ := h.limits
  have hf (n j) : Family ν ((D n j).entries H) :=
    h.family.take fun i => .inr ((D n j).s i)
  choose M hm using fun n j => square_best (hf n j) (hl j) (hz j) ((hd j).1 n)
  choose L he using fun n => square_join h.family h.orth (D n) (M n)
  refine ⟨L,fun j => squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun n => ?_) (hd j).2⟩
  rw [he]
  exact hm n j (D n j).c (D n j).b

end Subthree.Frob.Loeb
