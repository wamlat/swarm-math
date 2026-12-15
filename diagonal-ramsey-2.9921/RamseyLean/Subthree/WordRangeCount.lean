import Subthree.WordTwoEntry

/-! Computing an unrestricted product of counts on embedded label sets. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L I J : Type} [Fintype W] [Fintype L] [Fintype I] [Fintype J]
  {μ : Weights W} {u v : W → L → ℝ} {G : L → L → Prop}
  {a : I → L} {b : J → L}

omit [Fintype W] in
lemma matches_range (ha : Function.Injective a) (u v : W → L → ℝ) (x y : W) :
    matchesAt (inClass u (Set.range a)) v x y =
      matchesAt (fun w i => u w (a i)) (fun w i => v w (a i)) x y := by
  symm
  apply Fintype.sum_of_injective a ha
  · exact fun l hl => by simp [inClass,hl]
  intro i
  simp [inClass]

omit [Fintype W] in
lemma two_full (ha : Function.Injective a) (hb : Function.Injective b)
    (u v : W → L → ℝ) (x y : W) :
    selectCount u v (selected (twoSets a b)) x y =
      matchesAt (fun w i => u w (a i)) (fun w i => v w (a i)) x y *
      matchesAt (fun w i => u w (b i)) (fun w i => v w (b i)) x y := by
  rw [selected_prod,Fin.prod_univ_two,← matches_range ha,← matches_range hb]
  rfl

end Subthree.Labels
