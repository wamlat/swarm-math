import Subthree.PivotTruncated

/-! Package simultaneous limits along selections by one nonnegative error of vanishing mean. -/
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
def Typical (μ : ∀ i, Weights (W i)) (P : (∀ i, W i) → Prop) : Prop :=
  ∃ e : ∀ i, W i → ℝ, (∀ i w, 0 ≤ e i w) ∧
    Tendsto (fun i => (μ i).mean (e i)) U (𝓝 0) ∧
    ∀ w : ∀ i, W i, Tendsto (fun i => e i (w i)) U (𝓝 0) → P w

lemma Typical.pure (μ : ∀ i, Weights (W i)) (h : ∀ w, P w) : Typical μ P := by
  refine ⟨fun _ _ => 0,fun _ _ => le_rfl,?_,fun w _ => h w⟩
  simp [Weights.mean_const]

lemma Typical.mono (h : Typical μ P) (h' : ∀ w, P w → Q w) : Typical μ Q := by
  obtain ⟨e,hn,ht,hw⟩ := h
  exact ⟨e,hn,ht,fun w h => h' w (hw w h)⟩

lemma Typical.and (h : Typical μ P) (k : Typical μ Q) :
    Typical μ (fun w => P w ∧ Q w) := by
  obtain ⟨e,hn,ht,hw⟩ := h
  obtain ⟨g,hg,hu,hv⟩ := k
  refine ⟨fun i w => e i w + g i w,fun i w => add_nonneg (hn i w) (hg i w),?_,?_⟩
  · simpa only [Weights.mean_add,add_zero] using ht.add hu
  intro w hh
  exact ⟨hw w (squeeze_zero (fun i => hn i _) (fun i => le_add_of_nonneg_right (hg i _)) hh),
    hv w (squeeze_zero (fun i => hg i _) (fun i => le_add_of_nonneg_left (hn i _)) hh)⟩

lemma Typical.of_mean (hn : ∀ i w, 0 ≤ f i w)
    (ht : Tendsto (fun i => (μ i).mean (f i)) U (𝓝 0)) :
    Typical μ (fun w => Tendsto (fun i => f i (w i)) U (𝓝 0)) :=
  ⟨f,hn,ht,fun _ h => h⟩

lemma InProb.typical (h : InProb μ f) :
    Typical μ (fun w => Tendsto (fun i => f i (w i)) U (𝓝 0)) :=
  ⟨trunc f,trunc_nn f,h.truncated,fun _ => untruncate⟩

lemma Typical.of_energy (h : Tendsto (fun i => Weighted.energy (μ i) (f i)) U (𝓝 0)) :
    Typical μ (fun w => Tendsto (fun i => f i (w i)) U (𝓝 0)) :=
  (InProb.of_energy h).typical

end Cells

end Subthree.Frob
