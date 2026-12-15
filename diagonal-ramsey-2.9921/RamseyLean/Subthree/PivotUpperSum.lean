import Subthree.PivotUpper

/-! Upper bounds for finite sums and an equivalent eventual estimate. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Cells
variable {W I J : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b c M : ℝ}

variable {E : Event W} {f g e q : ∀ i, W i → ℝ}

variable {P Q : (∀ i, W i) → Prop}
variable {u v z : ℕ → ℝ} {t : ℝ}
lemma AtMost.sum {L : Type} [Fintype L] {u : L → ℕ → ℝ} {a : L → ℝ}
    (h : ∀ l, AtMost (u l) (a l)) :
    AtMost (fun i => ∑ l, u l i) (∑ l, a l) := by
  unfold AtMost at h
  choose z hz he using h
  refine ⟨fun i => ∑ l, z l i,tendsto_finsetSum univ fun l _ => hz l,?_⟩
  filter_upwards [(eventually_all_finset (univ : Finset L)).mpr fun l _ => he l] with i hi
  exact sum_le_sum hi

lemma AtMost.total {k : ℕ} {u : Fin k → ℕ → ℝ} (h : ∀ l, AtMost (u l) a) :
    AtMost (fun i => ∑ l, u l i) (k*a) := by
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    AtMost.sum (a := fun _ => a) h

lemma AtMost.of_eventually (h : ∀ a, b < a → ∀ᶠ i in U, u i ≤ a) : AtMost u b := by
  refine ⟨fun i => max b (u i),?_,.of_forall fun _ => le_max_right _ _⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hs := half_pos he
  filter_upwards [h (b+ε/2) (lt_add_of_pos_right b hs)] with i hi
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _)),sub_lt_iff_lt_add]
  exact max_lt (lt_add_of_pos_left b he) (hi.trans_lt (by linarith))


end Cells

end Subthree.Frob
