import Subthree.BiasThinPair

/-! Vanishing on the original count and Gaussian coordinates gives every needed scalar moment recurrence. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Poisson
variable {H : J → Ω → ℝ} {D : K → Ω → ℕ} {s : A → J}
  {S : Finset K} {c : ↥S → ℝ} {d : A → ℝ}
open Tensor.Rooted

omit [MeasurableSpace Ω] in
lemma combine_eq (D : K → Ω → ℕ) (H : J → Ω → ℝ) (S : Finset K) (s : A → J)
    (c : ↥S → ℝ) (d : A → ℝ) :
    combine (mask c d) (Sum.map Subtype.val s) (together D H) =
      couple (packed S c D) (linear d s H) := by
  funext l ω
  cases l <;> simp [combine,linear,Fintype.sum_sum_type,mask,kind,together,couple,packed,code,
    Poisson.project,state]

theorem Thin.recurs (h : Thin ν (together D H) kind) : Recurs ν D H := by
  intro A _ s S c _ d
  have hc := h.combine (mask_respects c d Subtype.val s)
  rw [combine_eq] at hc
  exact ⟨_,thin_pair hc⟩

theorem Thin.independent [IsProbabilityMeasure ν] (h : Thin ν (together D H) kind)
    (hd : FactorialLaw ν D) (hg : Family ν H) : Separate ν D H :=
  Recurs.separate h.recurs hd hg

end Subthree.Frob.Loeb.Bias
