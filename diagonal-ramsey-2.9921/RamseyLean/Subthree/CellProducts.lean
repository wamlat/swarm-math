import Subthree.CellPredictionSquare

/-! An arbitrary finite product of the unpredicted factors can be tested as a single tensor evaluation. -/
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
variable {h : HasMoments μ x} {p : ℕ → Level W}
  (hp : Exhausts h p b) (hu : Uniform h M)

def factors (s : Finset A) (z : A → Seq (Cols I)) : Seq (Slots ↥s I) :=
  Ultra.Seq.mk (H := Slots ↥s I) (fun i => word fun a : s => (z a.val).val i) (by
    apply of_limit
    simp only [word_norm]
    exact tendsto_finsetProd univ fun a _ => image_norm (z a.val))

omit [Fintype A] [∀ i, Fintype (W i)] in
lemma factors_apply (s : Finset A) (z : A → Seq (Cols I))
    (x : ∀ i, W i → Vec (I i)) (i : ℕ) (w : W i) :
    ⟪(factors s z).val i,rowPower (↥s) x i w⟫ = ∏ a ∈ s, ⟪(z a).val i,x i w⟫ := by
  change ⟪word (fun a : s => (z a.val).val i),word (fun _ : s => x i w)⟫ = _
  rw [word_inner]
  exact Finset.prod_attach s (fun a => ⟪(z a).val i,x i w⟫)

include hp hu in
omit [Fintype A] in
lemma Exhausts.mixed_prod (s : Finset A) (z : A → Seq (Cols I)) (y : Seq (Cols I))
    {f : ∀ _ : ℕ, ∀ i, W i → ℝ} (hf : ∀ᶠ k : ℕ × ℕ in successive,
      ∀ w, |f k.1 k.2 w| ≤ a) :
    Tendsto (fun k : ℕ × ℕ => (μ k.2).mean fun w =>
      f k.1 k.2 w * ((p k.1).err h y k.2 w *
        ∏ j ∈ s, ⟪(z j).val k.2,x k.2 w⟫)) successive (𝓝 0) := by
  simpa only [factors_apply] using hp.mixed_small hu y (factors s z) (h.rows (↥s)) hf


end Level

end Cells

end Subthree.Frob
