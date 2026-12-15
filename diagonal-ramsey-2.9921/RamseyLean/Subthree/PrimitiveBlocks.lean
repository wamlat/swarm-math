import Subthree.SlotCrossing

/-! Primitive means orthogonal to products over every proper split.
A primitive block crossing another split makes the product orthogonal
to every tensor factored across that split. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

abbrev Slots (A : Type) (I : ℕ → Type) := Cols (fun i => A → I i)

def combine (e : B ⊕ C ≃ A) (x : Seq (Slots B I)) (y : Seq (Slots C I)) :
    Seq (Slots A I) :=
  boxes (I := fun i => B → I i) (J := fun i => C → I i) (K := fun i => A → I i)
    (fun i => glue e (I i)) x y

def Primitive (z : Space (Slots A I)) : Prop :=
  ∀ (B C : Type) [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Nonempty B] [Nonempty C] (e : B ⊕ C ≃ A) (x : Seq (Slots B I)) (y : Seq (Slots C I)),
    ⟪z,image (combine e x y)⟫ = 0

lemma Primitive.weak {x : Seq (Slots B I)} (h : Primitive (image x))
    (p : B → Prop) [DecidablePred p] (hp : ∃ b, p b) (hn : ∃ b, ¬ p b) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ i in U, Op (flat (splitBy p (I i)) (x.val i)) c := by
  let : Nonempty (Pos p) := nonempty_subtype.mpr hp
  let : Nonempty (Neg p) := nonempty_subtype.mpr hn
  exact weak_of_orthogonal (I := fun i => Pos p → I i) (J := fun i => Neg p → I i)
    (K := fun i => B → I i) (fun i => splitBy p (I i)) x
    (h _ _ (Equiv.sumCompl p)) c hc

theorem Primitive.crossing {a : Seq (Slots B I)} (ha : Primitive (image a))
    (e : B ⊕ C ≃ A) (p : A → Prop) [DecidablePred p]
    (hp : ∃ b, pl e p b) (hn : ∃ b, ¬ pl e p b)
    (b : Seq (Slots C I)) (y : Seq (Slots A I))
    (hy : ∀ i, Factors p (y.val i)) :
    ⟪image (combine e a b),image y⟫ = 0 := by
  let r := ‖image b‖ * ‖image y‖
  have hl : Tendsto (fun c : ℝ => c*r) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using ht.mul_const r
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with c hc
  change 0 < c at hc
  apply le_of_tendsto_of_tendsto (image_inner (combine e a b) y).abs
    (((image_norm b).mul (image_norm y)).const_mul c)
  filter_upwards [ha.weak (pl e p) hp hn c hc] with i hi
  exact slot_test e p (a.val i) (b.val i) (y.val i) (hy i) hc.le hi

end Tensor
end Subthree.Frob
