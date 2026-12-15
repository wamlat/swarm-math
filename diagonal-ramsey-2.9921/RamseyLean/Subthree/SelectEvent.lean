import Subthree.PivotLogLimit

/-! Choose a point of a positive-probability event with controlled nonnegative cost. -/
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

lemma select_cost (hp : 0 < prob μ E) (hq : ∀ i w, 0 ≤ q i w)
    (hb : Bounded fun i => (μ i).mean (q i)) :
    ∃ w : ∀ i, W i, (∀ᶠ i in U, w i ∈ E i) ∧ Bounded (fun i => q i (w i)) := by
  obtain ⟨B,hB⟩ := hb
  let D := (B+1)/prob μ E
  have he : B < D * prob μ E := by
    rw [show D = (B+1)/prob μ E from rfl,div_mul_cancel₀ _ hp.ne']
    linarith
  let p := fun i (w : W i) => w ∈ E i ∧ q i w ≤ D
  have hx : ∀ᶠ i in U, ∃ w, p i w := by
    filter_upwards [hB,((prob_lim μ E).const_mul D).eventually (lt_mem_nhds he)] with i hi ht
    by_contra hn
    have hh : D * (μ i).mean (mark E i) ≤ (μ i).mean (q i) := by
      rw [← Weights.mean_scale]
      apply (μ i).mean_mono
      intro w
      unfold mark
      split
      · next hw =>
        rw [mul_one]
        exact le_of_not_ge fun h => hn ⟨w,hw,h⟩
      rw [mul_zero]
      exact hq i w
    exact ht.not_ge (hh.trans ((le_abs_self _).trans hi))
  have hall (i : ℕ) : ∃ w, (∃ v, p i v) → p i w := by
    by_cases hi : ∃ v, p i v
    · exact ⟨_,fun _ => hi.choose_spec⟩
    have hn : Nonempty (W i) := by
      by_contra hh
      have : IsEmpty (W i) := not_nonempty_iff.mp hh
      have := (μ i).total
      simp at this
    exact ⟨hn.some,fun h => (hi h).elim⟩
  choose w hw using hall
  have hv := hx.mono fun i hi => hw i hi
  exact ⟨w,hv.mono fun _ hi => hi.1,D,hv.mono fun i hi =>
    (abs_of_nonneg (hq i _)).le.trans hi.2⟩


end Cells

end Subthree.Frob
