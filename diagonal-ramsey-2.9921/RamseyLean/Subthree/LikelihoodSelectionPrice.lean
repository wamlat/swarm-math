import Subthree.LikelihoodSelection

/-! The cost of the positive parts of all normalized quadratic responses is at most the regular price. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}
variable {l : Filter Sample} {Y : Matrix I I ℝ}
variable {p' : ℕ} {a : ℝ}
open Ent.Normal (turn turn_meas turn_pair turn_square)
open scoped ENNReal
variable {z : X.J → ℝ} {s₀ : ℝ}
variable {X} {w : X.Ω → ℝ}
variable (D : Pick X d)

def Pick.rent (z : X.J → ℝ) (t : ℝ) :=
  (t^2 * (D.bias z)^2 + ∑ i, Regular.f (t * max 0 (D.theta i)))/2

theorem Pick.paid (hd : 0 < d) {z : X.J → ℝ} (hz : ∑ j, (z j)^2 = 1)
    (ht : 0 ≤ t) (ht' : t < 1) : D.rent z t ≤ Regular.cost d t := by
  let I := {i : X.I // 0 ≤ D.theta i}
  let e := (Fintype.equivFin I).symm
  let u := e.toEmbedding.trans (Function.Embedding.subtype (fun i => 0 ≤ D.theta i))
  have hu (i) : 0 ≤ D.theta (u i) := (e i).property
  obtain ⟨S⟩ := D.selection hd hz u hu
  have he : (∑ i, Regular.f (t * D.theta (u i))) =
      ∑ i, Regular.f (t * max 0 (D.theta i)) := by
    apply Fintype.sum_of_injective u u.injective
    · intro i hi
      have h : D.theta i ≤ 0 := by
        by_contra! hp
        have hj : i ∈ Set.range u := by
          refine ⟨e.symm ⟨i,hp.le⟩,?_⟩
          change (e (e.symm _)).val = i
          rw [Equiv.apply_symm_apply]
        exact hi hj
      rw [max_eq_left h,mul_zero,Regular.f]
      simp
    intro i
    rw [max_eq_right (hu i)]
  have hx := S.paid hd ht ht'
  change (t^2 * |D.bias z|^2 + ∑ i, Regular.f (t * D.theta (u i)))/2 ≤ _ at hx
  rw [sq_abs,he] at hx
  exact hx

end Chaos

end Subthree.Frob.Residual.Retain
