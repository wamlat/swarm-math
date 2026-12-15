import Subthree.NoSquares

/-! Upgrade the vanishing list test to a bound uniform over all label sets and all admissible pairs at fixed constants. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

def countTest (D : RowOp R.Row R.pwr) (i : ℕ) {I : Type} [Fintype I]
    (f g : R.Row i → I → ℝ) :=
  (R.rowWeights i).avg (fun w v => Labels.matchesAt f g w v * R.kernel D i w v)

def NoCounts (D : RowOp R.Row R.pwr) : Prop :=
  ∀ (k l : ℕ) (A B : ℝ) {ε : ℝ}, 0 < ε →
    ∀ᶠ i in U, ∀ {I : Type} [Fintype I] (f g : R.Row i → I → ℝ),
      Labels.Family (R.rowWeights i) f (R.pwr i) k A →
      Labels.Family (R.rowWeights i) g (R.pwr i) l B →
      |R.countTest D i f g| ≤ ε

theorem no_counts (D : RowOp R.Row R.pwr)
    (h : ∀ {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
      {X Y : Lists R.Row I R.pwr}, X.μ = R.rowWeights → Y.μ = R.rowWeights →
      Tendsto (fun i => R.countTest D i (X.f i) (Y.f i)) U (𝓝 0)) :
    R.NoCounts D := by
  classical
  intro k l A B ε he
  by_contra hn
  let bad (i : ℕ) (I : Type) [Fintype I] (f g : R.Row i → I → ℝ) :=
    Labels.Family (R.rowWeights i) f (R.pwr i) k A ∧
    Labels.Family (R.rowWeights i) g (R.pwr i) l B ∧ ε < |R.countTest D i f g|
  let fails (i : ℕ) := ∃ (I : Type) (_ : Fintype I) (f g : R.Row i → I → ℝ), bad i I f g
  have hv : ∀ᶠ i in U, fails i := by
    rw [← Ultrafilter.frequently_iff_eventually]
    simpa only [Filter.Frequently,fails,bad,not_exists,not_and,not_lt] using hn
  have hu (i : ℕ) : ∃ (I : Type) (_ : Fintype I) (f g : R.Row i → I → ℝ),
      fails i → bad i I f g := by
    by_cases hi : fails i
    · obtain ⟨I,e,f,g,hg⟩ := hi
      exact ⟨I,e,f,g,fun _ => hg⟩
    exact ⟨Unit,inferInstance,0,0,fun hv => (hi hv).elim⟩
  choose I e f g hfg using hu
  have hw := hv.mono fun i hi => hfg i hi
  let X : Lists R.Row I R.pwr := ⟨R.rowWeights,f,k,A,hw.mono fun _ hi => hi.1⟩
  let Y : Lists R.Row I R.pwr := ⟨R.rowWeights,g,l,B,hw.mono fun _ hi => hi.2.1⟩
  have ht := h (X := X) (Y := Y) rfl rfl
  obtain ⟨i,hi,hi'⟩ := (hw.and (ht.abs.eventually (ge_mem_nhds (by simpa using he :
    |(0:ℝ)| < ε)))).exists
  exact hi.2.2.not_ge hi'

end Subthree.Run
