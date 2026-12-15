import Subthree.LoebAtomBudget

/-! The ordered transform and variance budget hold for every finite collection of atoms. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}

variable (D : FiniteAtoms ν X J) (L : OrderedSizes D.c)

theorem FiniteAtoms.budget (D : FiniteAtoms ν X J) (L : OrderedSizes D.c) :
    AtomBound (second ν X) L.atRank := by
  refine ⟨L.sorted,L.rank_nn,fun S => ?_⟩
  have ht := L.total (g := charge) (by simp [charge])
  refine (ht.summable.sum_le_tsum S (fun _ _ => charge_nn _)).trans ?_
  rw [ht.tsum_eq,second,D.variance]
  exact le_add_of_nonneg_left D.hg

theorem FiniteAtoms.ordered (D : FiniteAtoms ν X J) : Nonempty (OrderedLaw ν X) := by
  obtain ⟨L⟩ := order_sizes D.hc
  refine ⟨⟨L.atRank,D.budget L,D.meas,?_⟩⟩
  intro t ht
  have hc (i : J) : D.c i * t < 1 := by
    obtain ⟨j,rfl⟩ := L.e.surjective i
    have hh := below_pole (D.budget L) ht j.val
    rw [OrderedSizes.atRank,dite_eq_left j.isLt] at hh
    exact hh
  have hh := L.total (g := fun a => higherAtom a t) (higher_zero t)
  rw [D.transform t hc,logValue,hh.tsum_eq,second,D.variance]
  congr 1
  simp only [higherAtom,charge,sum_sub_distrib,← sum_mul]
  ring

end Subthree.Frob.Loeb
