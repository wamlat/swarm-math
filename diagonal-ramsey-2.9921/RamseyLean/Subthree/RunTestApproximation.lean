import Subthree.RunPatternTest

/-! Approximation in mean square over matches suffices under a uniform second moment bound. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {E F Z : Projector R.Row}
open ProbabilityTheory Compare
variable {d : JointSample R}
open Frob.Prefix
variable {D : Series R.rowWeights R.pwr} {V : Paths d.Ω}
open Labels
variable {A : ℕ → Type} [∀ i, Fintype (A i)] {T S : Lists R.Row A R.pwr}
  {b : Bool → Prefix.Space → ℝ} {j : Bool}
variable {a b : ∀ i, A i → Finset (R.Col i)}
  {K : ∀ i, A i → R.Row i → R.Row i → ℝ}
variable {X Y : ℕ → R.Positions A} {H : R.Positions A}

def HitSquare (R : Run P) (T S : Lists R.Row A R.pwr) (X : ℕ → R.Positions A) :=
  ∃ B : ℝ, 0 < B ∧ ∀ k, ∀ᶠ i in U,
    R.hitMean T S (fun i l w v => X k i l w v ^ 2) i ≤ B

theorem HitSquare.extend (hx : R.HitSquare T S X)
    (ht : ∀ δ : ℝ, 0 < δ → ∃ G : R.Positions A, R.Against T S X G ∧
      ∀ᶠ i in U, R.hitMean T S (fun i l w v => (H i l w v - G i l w v)^2) i ≤ δ) :
    R.Against T S X H := by
  obtain ⟨B,hB,hx⟩ := hx
  apply Against.of_bound 3 (by norm_num)
  intro ε he
  let t := ε / B
  have hp : 0 < t := div_pos he hB
  obtain ⟨G,hg,ho⟩ := ht (t*ε) (mul_pos hp he)
  filter_upwards [hg.small he] with k hk
  filter_upwards [hk,hx k,ho,T.valid,S.valid] with i hi ha hb ht hs
  have hj := (onHits_young (R.rowWeights i) ht.nonneg hs.nonneg (X k i)
    (fun l w v => H i l w v - G i l w v) hp).trans
      (add_le_add (mul_le_mul_of_nonneg_left ha hp.le)
        (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hp.le)))
  rw [inv_mul_cancel_left₀ hp.ne',show t*B = ε from div_mul_cancel₀ _ hB.ne'] at hj
  simp only [mul_sub,onHits_sub] at hj
  unfold hitMean at hi ⊢
  exact (abs_le.mpr ⟨by linarith only [(abs_le.mp hj).1,(abs_lt.mp hi).1],
    by linarith only [(abs_le.mp hj).2,(abs_lt.mp hi).2]⟩)

end Subthree.Run
