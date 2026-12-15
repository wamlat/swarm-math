import Subthree.LoebInvRoot

/-! A sufficient interpolation hypothesis written in terms of the coefficients of a multiaffine determinant. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {H : J → Ω → ℝ}
  {P : J → ExpSum} {t z : J → ℝ} {s : Finset J}
variable {X : ℝ → J → Ω → ℝ} {d : Finset J → ℝ → ℝ} {u : ℝ}

def denominator (d : Finset J → ℝ → ℝ) (t : J → ℝ) (u : ℝ) :=
  ∑ s, d s u * rateProd s t

def denomSlope (d : Finset J → ℝ → ℝ) (t : J → ℝ) (u : ℝ) :=
  ∑ s, deriv (d s) u * rateProd s t

structure Interpolates (ν : Measure Ω) (X : ℝ → J → Ω → ℝ)
    (d : Finset J → ℝ → ℝ) : Prop where
  meas : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ j, Measurable (X u j)
  diff : ∀ s, Differentiable ℝ (d s)
  decreases : ∀ s, AntitoneOn (d s) (Set.Icc 0 1)
  transform : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ t : J → ℝ, 0 ≤ t →
    laplaceSq ν (X u) t ^ 2 * denominator d t u = 1

lemma Interpolates.denom_deriv (h : Interpolates ν X d) (t : J → ℝ) (u : ℝ) :
    HasDerivAt (denominator d t) (denomSlope d t u) u :=
  HasDerivAt.fun_sum (A := fun s v => d s v * rateProd s t)
    fun s _ => (h.diff s u).hasDerivAt.mul_const _

lemma Interpolates.sign (h : Interpolates ν X d) (s : Finset J)
    (hu : u ∈ interior (Set.Icc (0:ℝ) 1)) : deriv (d s) u ≤ 0 := by
  rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hu)]
  exact (h.decreases s).derivWithin_nonpos

lemma Interpolates.value (h : Interpolates ν X d) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) :
    0 < denominator d t u ∧ invRoot (denominator d t u) = laplaceSq ν (X u) t :=
  invRoot_identity (laplace_nonneg ν (X u) t) (h.transform u hu t ht)

end Subthree.Frob.Loeb
