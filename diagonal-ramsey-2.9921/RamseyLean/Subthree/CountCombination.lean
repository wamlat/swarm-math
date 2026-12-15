import Subthree.CountSupport

/-! Summing the finite mark function over the actual tracks recovers the linear combination of counts. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable [∀ i, DecidableEq (W i)] {J : ℕ → Type} [∀ i, Fintype (J i)]
  [∀ i, DecidableEq (J i)] {Q : Partition W n}
variable {D : Series μ n} {Λ : Measure Space}
  {Ω : Type} [MeasurableSpace Ω] {V : Paths Ω} {P : Measure Ω}

lemma Series.total (D : Series μ n) (V : Paths Ω) (m : ℕ) (j : Bool) (ω : Ω) :
    V.total (D.depth m j) Set.univ (D.value m j) ω =
      ∑ a, (D.batch m j).c a * readout (V.data ω) (D.loc m j a) := by
  unfold Paths.total value
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum,← V.read (D.loc_le m j a) ω]
  rfl

def Series.combo (D : Series μ n) (m : ℕ) (j : Bool) (H : History) (g : D.Index → ℝ) :=
  ∑ a, (D.batch m j).c a *
    (readout H (D.loc m j a) - g ⟨m,j,a⟩)

lemma Series.compensation (D : Series μ n) (h : Coordinates (V.intensity P))
    {g : D.Index → ℝ} (hg : ∀ a, (∫ y, coord (D.code a) y ∂V.intensity P) = g a)
    (m : ℕ) (j : Bool) (ω : Ω) :
    V.compensate P (D.depth m j) (D.value m j) ω = D.combo m j (V.data ω) g := by
  rw [Paths.compensate,Pi.sub_apply,D.total,D.integral h,combo,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [mul_sub,loc,hg]

end Subthree.Frob.Prefix
