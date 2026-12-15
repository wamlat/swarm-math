import Subthree.LoebProjectedAtoms

/-! Sort any finite list of nonnegative atom sizes and append zeros without changing sums of functions vanishing at zero. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}

structure OrderedSizes (f : J → ℝ) where
  e : Fin (Fintype.card J) ≃ J
  nonneg : ∀ j, 0 ≤ f j
  order : Antitone (f ∘ e)

theorem order_sizes {f : J → ℝ} (hf : ∀ j, 0 ≤ f j) : Nonempty (OrderedSizes f) := by
  let p := (Fintype.equivFin J).symm
  let g := fun i => -f (p i)
  refine ⟨⟨(Tuple.sort g).trans p,hf,?_⟩⟩
  exact fun _ _ hij => neg_le_neg_iff.mp (Tuple.monotone_sort g hij)

variable {f : J → ℝ} (D : OrderedSizes f)

def OrderedSizes.atRank (n : ℕ) :=
  if h : n < Fintype.card J then f (D.e ⟨n,h⟩) else 0

lemma OrderedSizes.rank_nn (n : ℕ) : 0 ≤ D.atRank n := by
  unfold atRank
  split
  · exact D.nonneg _
  exact le_rfl

lemma OrderedSizes.sorted : Antitone D.atRank := by
  intro i j h
  by_cases hj : j < Fintype.card J
  · have hi := h.trans_lt hj
    rw [atRank,atRank,dite_eq_left hj,dite_eq_left hi]
    exact D.order (show (⟨i,hi⟩ : Fin _) ≤ ⟨j,hj⟩ from h)
  rw [atRank,dite_eq_right hj]
  exact D.rank_nn _

theorem OrderedSizes.total {g : ℝ → ℝ} (hg : g 0 = 0) :
    HasSum (fun i => g (D.atRank i)) (∑ j, g (f j)) := by
  have he : (∑ i ∈ range (Fintype.card J), g (D.atRank i)) = ∑ j, g (f j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => g (D.atRank i)),← D.e.sum_comp (fun j => g (f j))]
    exact sum_congr rfl fun i _ => by rw [atRank,dite_eq_left i.isLt]
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero fun i hi => by
    rw [atRank,dite_eq_right (mt mem_range.mpr hi),hg]

end Subthree.Frob.Loeb
