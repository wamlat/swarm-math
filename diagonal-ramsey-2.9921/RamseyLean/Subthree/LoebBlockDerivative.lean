import Subthree.LoebBlockSegment

/-! Polynomial dependence of every principal minor on the interpolation parameter. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {H : J → Ω → ℝ}
  {P : J → ExpSum} {t z : J → ℝ} {s : Finset J}
open _root_.Matrix
variable {M N : Matrix J J ℝ} {p : J → Bool} {u v : ℝ}
variable [DecidableEq J]

lemma det_differentiable (p : J → Bool) (M : Matrix J J ℝ) :
    Differentiable ℝ (fun u => (attenuate p u M).det) := by
  have he (i j : J) : Differentiable ℝ (fun u => attenuate p u M i j) := by
    by_cases h : p i = p j
    · simp only [attenuate,of_apply,ite_eq_left h]
      exact differentiable_const _
    simp only [attenuate,of_apply,ite_eq_right h]
    fun_prop
  simp_rw [det_apply']
  apply Differentiable.fun_sum
  intro σ _
  apply Differentiable.mul (differentiable_const _)
  rw [show (fun u => ∏ i, attenuate p u M (σ i) i) =
      ∏ i, (fun u => attenuate p u M (σ i) i) from by funext u; rw [Finset.prod_apply]]
  exact
    Differentiable.finsetProd (u := univ) (f := fun i u => attenuate p u M (σ i) i)
      (fun i _ => he (σ i) i)

def minorPath (p : J → Bool) (M : Matrix J J ℝ) (s : Finset J) (u : ℝ) :=
  (principal (attenuate p u M) s).det

omit [Fintype J] in
lemma minor_differentiable (p : J → Bool) (M : Matrix J J ℝ) (s : Finset J) :
    Differentiable ℝ (minorPath p M s) :=
  det_differentiable (p ∘ (Subtype.val : s → J)) (principal M s)

omit [Fintype J] in
theorem minor_decreases (p : J → Bool) (hm : M.PosSemidef) (s : Finset J) :
    AntitoneOn (minorPath p M s) (Set.Icc (0:ℝ) 1) :=
  det_decreases (p ∘ (Subtype.val : s → J)) (hm.submatrix _)

end Subthree.Frob.Loeb
