import Subthree.PivotMultiplier

/-! An integrable upper comparison from typical rows with two bounded scores. -/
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
lemma Typical.compare (h : Typical μ P) (hq : ∀ i w, 0 ≤ q i w)
    (hb : Bounded fun i => (μ i).mean (q i))
    (hm : ∀ᶠ i in U, ∀ w, f i w ≤ M)
    (hn : ∀ᶠ i in U, ∀ w, 0 ≤ g i w)
    (hl : ∀ w, P w → Bounded (fun i => q i (w i)) →
      AtMost (fun i => f i (w i) - g i (w i)) 0)
    (hg : AtMost (fun i => (μ i).mean (g i)) b) :
    AtMost (fun i => (μ i).mean (f i)) b := by
  have he : ∀ᶠ i in U, ∀ w, f i w - g i w ≤ M := by
    filter_upwards [hm,hn] with i hi hs w
    exact (sub_le_self _ (hs w)).trans (hi w)
  have ht := (h.bound hq hb he hl).add hg
  simpa only [Weights.mean_sub,sub_add_cancel,zero_add] using ht

lemma Typical.tight_pair {x y : ∀ i, W i → ℝ}
    (h : Typical μ P)
    (hx : Bounded fun i => Weighted.energy (μ i) (x i))
    (hy : Bounded fun i => Weighted.energy (μ i) (y i))
    (hm : ∀ᶠ i in U, ∀ w, f i w ≤ M)
    (hn : ∀ᶠ i in U, ∀ w, 0 ≤ g i w)
    (hl : ∀ w, P w → Bounded (fun i => x i (w i)) → Bounded (fun i => y i (w i)) →
      AtMost (fun i => f i (w i) - g i (w i)) 0)
    (hg : AtMost (fun i => (μ i).mean (g i)) b) :
    AtMost (fun i => (μ i).mean (f i)) b := by
  let q := fun i w => (x i w)^2 + (y i w)^2
  have hb : Bounded fun i => (μ i).mean (q i) := by
    simp only [q,Weights.mean_add]
    exact hx.add hy
  apply h.compare (q := q) (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hb hm hn _ hg
  intro w hw he
  exact hl w hw (bounded_square he (.of_forall fun _ => le_add_of_nonneg_right (sq_nonneg _)))
    (bounded_square he (.of_forall fun _ => le_add_of_nonneg_left (sq_nonneg _)))

end Cells

end Subthree.Frob
