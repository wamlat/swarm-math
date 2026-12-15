import Subthree.LoebFatouEventually

/-! Convergence at the finitely many active ordinals suffices to pass the weighted error to the limit. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}

lemma gap_limit (t d : ℕ) (f : ℕ → ℝ) {g : ℕ → ℕ → ℝ} {z : ℕ → ℝ}
    (h : ∀ l < t, Tendsto (fun m => g m l) atTop (𝓝 (z l))) :
    Tendsto (fun m => gap d t f (g m)) atTop (𝓝 (gap d t f z)) := by
  exact (tendsto_finsetSum (range t) fun l hl =>
    ((tendsto_const_nhds (x := f l)).sub (h l (mem_range.mp hl))).abs).const_mul ((t:ℝ)^d)

lemma gap_limit_integral {t : Ω → ℕ} {f z : Ω → ℕ → ℝ} {g : ℕ → Ω → ℕ → ℝ}
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᵐ x ∂P, ∀ l < t x, Tendsto (fun m => g m x l) atTop (𝓝 (z x l)))
    (d : ℕ) (hb : ∀ᶠ m in atTop, Integrable (fun x => gap d (t x) (f x) (g m x)) P ∧
      (∫ x, gap d (t x) (f x) (g m x) ∂P) ≤ C) :
    Integrable (fun x => gap d (t x) (f x) (z x)) P ∧
      (∫ x, gap d (t x) (f x) (z x) ∂P) ≤ C :=
  Loeb.fatou_eventually (G := fun m x => gap d (t x) (f x) (g m x)) hc
    (h.mono fun x hx => gap_limit _ _ _ (g := fun m => g m x) hx) (fun _ _ => gap_nn ..) hb

end Subthree.Frob.Prefix
