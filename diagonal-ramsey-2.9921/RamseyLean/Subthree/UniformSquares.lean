import Subthree.RegularSquareTest

/-! Choose a violating array at each index to upgrade the vanishing result to a uniform bound for all fixed constants. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

open Quad

def squareTest (D : RowOp R.Row R.pwr) (i : ℕ) {I : Type} [Fintype I]
    (x : R.Row i → Tensor.Vec I) :=
  (R.pwr i:ℝ) * (R.rowWeights i).avg (fun w v => ⟪x w,x v⟫^2 * R.kernel D i w v)

theorem uniform_squares (j : Bool) {D : RowOp R.Row R.pwr}
    (hd : D.Positive) (hb : D.Dominated (R.matrixFactor j))
    (ho : D.elem ∈ (Generator.generated R.quadRows)ᗮ)
    {A B ε : ℝ} (k : ℕ) (ha : 1 ≤ A) (hb' : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ i in U, ∀ x : R.Row i → Tensor.Vec (R.quadIndex i),
      Fit (R.rowWeights i) x (R.pwr i) A B → Occupies x (R.pwr i) k →
      |R.squareTest D i x| ≤ ε := by
  by_contra hn
  have hv : ∀ᶠ i in U, ∃ x : R.Row i → Tensor.Vec (R.quadIndex i),
      Fit (R.rowWeights i) x (R.pwr i) A B ∧ Occupies x (R.pwr i) k ∧
        ε < |R.squareTest D i x| := by
    rw [← Ultrafilter.frequently_iff_eventually]
    simpa only [Filter.Frequently,not_exists,not_and,not_lt] using hn
  obtain ⟨x,hx⟩ := witnesses hv
  have ht : Tendsto (fun i => R.squareTest D i (x i)) U (𝓝 0) :=
    R.regular_square j hd hb ho ha hb' (hx.mono fun _ hi => ⟨hi.1,hi.2.1⟩)
  obtain ⟨i,hi,hi'⟩ := (hx.and (ht.abs.eventually (ge_mem_nhds (by simpa using he :
    |(0:ℝ)| < ε)))).exists
  exact hi.2.2.not_ge hi'

end Subthree.Run
