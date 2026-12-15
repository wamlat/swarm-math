import Subthree.CellReplacement

/-! Averaging products of cell predictions recovers the limiting tensor moment on each block test. -/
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

namespace Level
variable {P Q R : Level W}

omit [∀ i, Fintype (W i)] in
lemma assemble_eval (e : B × D ≃ A) (z : D → Seq (Slots B I))
    (x : ∀ i, W i → Vec (I i)) (i : ℕ) (w : W i) :
    ⟪(assemble e z).val i,rowPower A x i w⟫ =
      ∏ d, ⟪(z d).val i,rowPower B x i w⟫ := by
  change ⟪blocks e (fun d => (z d).val i),word (fun _ : A => x i w)⟫ = _
  rw [← blocks_word e,blocks_inner]
  rfl

theorem Exhausts.factor_test {h : HasMoments μ x} {p : ℕ → Level W}
    (hp : Exhausts (h.rows B) p b) (hu : Uniform (h.rows B) M)
    (e : B × D ≃ A) (z : D → Seq (Slots B I)) (f : Mask W) :
    Tendsto (fun l => ∑ a, mean μ (restrict ((p l).event a) f) *
      ∏ d, ⟪Ultra.image (z d),(p l).value (h.rows B) a⟫) atTop
      (𝓝 ⟪Ultra.image (assemble e z),Ultra.image (mass A h f)⟫) := by
  obtain ⟨N,hN⟩ := f.bound
  have he := hp.replace hu univ z (f := fun _ => f.f)
    (a := N) (graph_index.eventually hN)
  have hm := ((h.rows A).test (assemble e z) f).comp graph_index
  simp only [Function.comp_def,assemble_eval] at hm
  have ht := hm.sub he
  simp only [sub_sub_cancel,sub_zero] at ht
  apply (successive_iff (f := fun k => (μ k.2).mean (fun w =>
    f.f k.2 w * ∏ d, (p k.1).pred (h.rows B) (z d) k.2 w)) ?_).mp ht
  intro l
  exact (p l).weighted_lim μ f (fun a =>
    ∏ d, ⟪Ultra.image (z d),(p l).value (h.rows B) a⟫)


end Level

end Cells

end Subthree.Frob
