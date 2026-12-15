import Subthree.WordSubset

/-! A common bound for arbitrary classes assigned to the slots of an ordered selection. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {V : Type} [Fintype V] {ν : Weights V} {v : V → L → ℝ}
  {m e : ℕ} {D H : ℝ} {G : L → L → Prop}

theorem mixed_cost [DecidableEq W] [DecidableEq V]
    (hf : Family μ u n k C) (hg : Family ν v n m D)
    (hp : permits μ u n G) (hq : permits ν v n G)
    {f : W → ℝ} (h : ∀ x, |f x| ≤ 1) {g : V → ℝ} (h' : ∀ y, |g y| ≤ 1)
    {z : W → W} {r : V → V} (hz : Known z f) (hr : Known r g) (U' : Fin d → Set L) :
    let a := estimates μ z u
    let b := estimates ν r v
    |Samples.corr μ ν (selectCount u v (choices G U')) f g -
      Samples.corr μ ν (selectCount a b (selected U')) f g| ≤
      √(tvSquare μ z u n d * momentCap m d D) +
      √(tvSquare ν r v n d * momentCap k d C) +
      √(massOf μ a (omitted G d) * momentCap m d D) := by
  intro a b
  have ha := predicted_family hf z
  have hb := predicted_family hg r
  have hs : choices G U' ⊆ allowed G d := inter_subset_right
  have h₂ := hq.replace_subset ha h' h hr hs
  rw [corr_swap ν μ v,corr_swap ν μ (estimates ν r v)] at h₂
  let A := Samples.corr μ ν (selectCount u v (choices G U')) f g
  let B := Samples.corr μ ν (selectCount a v (choices G U')) f g
  let C' := Samples.corr μ ν (selectCount a b (choices G U')) f g
  let D' := Samples.corr μ ν (selectCount a b (selected U')) f g
  exact (abs_sub_le A C' D').trans (add_le_add
    ((abs_sub_le A B C').trans (add_le_add (hp.replace_subset hg h h' hz hs) h₂))
    (ha.restore hb h h' G U'))

end Subthree.Labels
