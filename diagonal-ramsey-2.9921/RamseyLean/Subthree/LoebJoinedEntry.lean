import Subthree.LoebPackEntries

/-! Realize addition of rectangular Gram entries with uniform directional estimates at the same graph scale. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor _root_.Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius
open Quad (SG Occupies place place_back place_disjoint place_op place_support)
variable [Fintype A] [Fintype B] [DecidableEq B]
  {ρ : Weights A} {x y u v : A → Vec B} {k l m n : ℕ} {a b c d : ℝ}

theorem pack_entries {r : ℕ} (hx : SG ρ x n k a) (hy : SG ρ y n l b)
    (hu : SG ρ u n m c) (hv : SG ρ v n r d) (he : (k+l+(m+r))*n ≤ Fintype.card B) :
    ∃ x' y' : A → Vec B, SG ρ x' n (k+l+(m+r)) (4*(a*(1+1^2)+c*(1+1^2))) ∧
      SG ρ y' n (k+l+(m+r)) (4*(b*(1+1^2)+d*(1+1^2))) ∧
      ∀ i j, ⟪x' i,y' j⟫ = ⟪x i,y j⟫ + ⟪u i,v j⟫ := by
  obtain ⟨S,hs,_,hY⟩ := common_support hx.support hy.support
  obtain ⟨T,ht,_,hV⟩ := common_support hu.support hv.support
  have hc : Fintype.card (↥S ⊕ ↥T) ≤ Fintype.card B := by
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
    rw [add_mul] at he
    exact (add_le_add hs ht).trans he
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f : ↥S ↪ B := Function.Embedding.inl.trans e
  let g : ↥T ↪ B := Function.Embedding.inr.trans e
  have hd (i j) : g j ≠ f i := fun h => Sum.inr_ne_inl (e.injective h)
  have h1 := hx.transform _ zero_le_one (place_op f) (place_support f x hs)
  have h2 := hy.transform _ zero_le_one (place_op f) (place_support f y hs)
  have h3 := hu.transform _ zero_le_one (place_op g) (place_support g u ht)
  have h4 := hv.transform _ zero_le_one (place_op g) (place_support g v ht)
  exact ⟨_,_,h1.add h3,h2.add h4,disjoint_entries f g hd hY hV⟩

end Subthree.Frob.Loeb
