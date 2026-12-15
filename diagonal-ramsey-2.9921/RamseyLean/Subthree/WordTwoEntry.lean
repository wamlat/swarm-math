import Subthree.WordTwoSlots

/-! Explicit expansion of the admissible words of length two, with one row test at each slot. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L I J : Type} [Fintype W] [Fintype L] [Fintype I] [Fintype J]
  {μ : Weights W} {u v : W → L → ℝ} {G : L → L → Prop}
  {a : I → L} {b : J → L}

omit [Fintype W] in
lemma two_entry (hg : ∀ l r, G l r → G r l)
    (ha : Function.Injective a) (hb : Function.Injective b) (u v : W → L → ℝ) (x y : W) :
    selectCount u v (choices G (twoSets a b)) x y =
      ∑ l, u x (a l) * v y (a l) *
        ∑ r, if G (a l) (b r) then u x (b r) * v y (b r) else 0 := by
  let p (z : I × J) : Fin 2 → L := ![a z.1,b z.2]
  have hp : Function.Injective p := by
    intro z w h
    exact Prod.ext (ha (congrFun h 0)) (hb (congrFun h 1))
  unfold selectCount
  have he (f : (Fin 2 → L) → ℝ) :
      ∑ w ∈ choices G (twoSets a b), f w =
        ∑ z : I × J, if G (a z.1) (b z.2) then f (p z) else 0 := by
    rw [← sum_filter]
    symm
    apply sum_bij (fun z _ => p z)
    · exact fun z hz => (choices_two hg _ _ _).mpr
        ⟨⟨⟨z.1,rfl⟩,⟨z.2,rfl⟩⟩,(mem_filter.mp hz).2⟩
    · exact fun _ _ _ _ h => hp h
    · intro w hw
      obtain ⟨⟨⟨l,hl⟩,⟨r,hr⟩⟩,h⟩ := (choices_two hg _ _ _).mp hw
      exact ⟨(l,r),mem_filter.mpr ⟨mem_univ _,by dsimp; rwa [hl,hr]⟩,
        funext (Fin.forall_fin_two.mpr ⟨hl,hr⟩)⟩
    · exact fun _ _ => rfl
  rw [he,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro l _
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  dsimp only
  split
  · simp only [monomial,Fin.prod_univ_two,p,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  · simp

end Subthree.Labels
