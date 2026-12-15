import Subthree.RootedSubspace

/-! Distinct primitive blocks meeting at the chosen slot are orthogonal. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable {p q : A → Prop} {a : A}

lemma separated (ha : p a) (hb : q a) (hc : ∃ b, p b ∧ ¬q b)
    {x : Seq (Slots (Pos p) I)} (y : Seq (Slots (Tensor.Neg p) I)) (hx : Primitive (image x))
    (u : Seq (Slots (Pos q) I)) (v : Seq (Slots (Tensor.Neg q) I)) :
    ⟪image (combine (Equiv.sumCompl p) x y),image (combine (Equiv.sumCompl q) u v)⟫ = 0 := by
  obtain ⟨b,hp,hq⟩ := hc
  exact hx.crossing (Equiv.sumCompl p) q ⟨⟨a,ha⟩,hb⟩ ⟨⟨b,hp⟩,hq⟩ y _
    (fun i => box_factors q (Equiv.sumCompl q) (fun w => w.property)
      (fun w => w.property) (u.val i) (v.val i))

lemma crossing (ha : p a) (hb : q a) (hne : p ≠ q)
    {x : Seq (Slots (Pos p) I)} (y : Seq (Slots (Tensor.Neg p) I)) (hx : Primitive (image x))
    {u : Seq (Slots (Pos q) I)} (v : Seq (Slots (Tensor.Neg q) I)) (hu : Primitive (image u)) :
    ⟪image (combine (Equiv.sumCompl p) x y),image (combine (Equiv.sumCompl q) u v)⟫ = 0 := by
  by_cases h : ∃ b, p b ∧ ¬q b
  · exact separated ha hb h y hx u v
  rw [real_inner_comm]
  apply separated hb ha _ v hu
  by_contra hh
  push Not at h hh
  exact hne (funext fun b => propext ⟨h b,hh b⟩)

end Subthree.Frob.Tensor.Rooted
