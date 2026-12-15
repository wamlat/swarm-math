import Subthree.PivotTypicalDraws

/-! An asymptotic upper bound along the graph filter with a converging majorant. -/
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
def AtMost (u : ℕ → ℝ) (b : ℝ) :=
  ∃ z : ℕ → ℝ, Tendsto z U (𝓝 b) ∧ ∀ᶠ i in U, u i ≤ z i

lemma AtMost.of_tendsto (h : Tendsto u U (𝓝 b)) : AtMost u b :=
  ⟨u,h,.of_forall fun _ => le_rfl⟩

lemma AtMost.mono (h : AtMost u b) (he : ∀ᶠ i in U, v i ≤ u i) : AtMost v b := by
  obtain ⟨z,hz,hs⟩ := h
  exact ⟨z,hz,(he.and hs).mono fun _ h => h.1.trans h.2⟩

lemma AtMost.le (h : AtMost u b) (ht : Tendsto u U (𝓝 a)) : a ≤ b := by
  obtain ⟨z,hz,hs⟩ := h
  exact le_of_tendsto_of_tendsto ht hz hs

lemma AtMost.eventually (h : AtMost u b) (ht : b < a) : ∀ᶠ i in U, u i < a := by
  obtain ⟨z,hz,hs⟩ := h
  exact (hs.and (hz.eventually (gt_mem_nhds ht))).mono fun _ h => h.1.trans_lt h.2

lemma AtMost.add (h : AtMost u a) (g : AtMost v b) : AtMost (fun i => u i + v i) (a+b) := by
  obtain ⟨y,hy,he⟩ := h
  obtain ⟨z,hz,hs⟩ := g
  exact ⟨_,hy.add hz,(he.and hs).mono fun _ h => add_le_add h.1 h.2⟩

lemma AtMost.const_mul (h : AtMost u a) (ht : 0 ≤ t) : AtMost (fun i => t * u i) (t*a) := by
  obtain ⟨z,hz,hs⟩ := h
  exact ⟨_,hz.const_mul t,hs.mono fun _ h => mul_le_mul_of_nonneg_left h ht⟩

lemma AtMost.exp (h : AtMost u a) : AtMost (fun i => Real.exp (u i)) (Real.exp a) := by
  obtain ⟨z,hz,hs⟩ := h
  exact ⟨_,hz.rexp,hs.mono fun _ h => Real.exp_le_exp.mpr h⟩

lemma AtMost.absorb (h : AtMost u a) (he : Tendsto (fun i => v i - u i) U (𝓝 0)) :
    AtMost v a := by
  have ht := h.add (AtMost.of_tendsto he)
  rw [add_zero] at ht
  exact ht.mono (.of_forall fun i => by simp)


end Cells

end Subthree.Frob
