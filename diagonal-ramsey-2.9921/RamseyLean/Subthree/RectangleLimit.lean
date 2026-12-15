import Subthree.RowRestriction

/-! Pass from every sequence of restrictions in the Hilbert space
to a uniform finite rectangle estimate. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def boxPair (A B : Matrix I I ℝ) (s t : Finset I) :=
  ∑ i ∈ s, ∑ j ∈ t, A i j * B i j

lemma boxPair_eq [DecidableEq I] (A B : Matrix I I ℝ) (s t : Finset I) :
    boxPair A B s t =
      ⟪Matrix.diagonal (fun i => if i ∈ s then (1:ℝ) else 0) * A *
        Matrix.diagonal (fun j => if j ∈ t then (1:ℝ) else 0),B⟫ := by
  rw [inner_entries]
  unfold boxPair
  symm
  refine (sum_subset (subset_univ s) ?_).symm.trans ?_
  · intro i _ hi
    simp [Matrix.mul_diagonal,Matrix.diagonal_mul,hi]
  refine sum_congr rfl fun i hi => ?_
  refine (sum_subset (subset_univ t) ?_).symm.trans ?_
  · intro j _ hj
    simp [Matrix.mul_diagonal,hj]
  exact sum_congr rfl fun j hj => by simp [Matrix.mul_diagonal,Matrix.diagonal_mul,hi,hj]

omit [Fintype I] in
lemma boxPair_comm (A B : Matrix I I ℝ) (s t : Finset I) :
    boxPair A B s t = boxPair B A s t :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

end Subthree.Frob
end
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (I i)]

def RectSmall (x y : Seq (Mats I I)) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, ∀ s t : Finset (I i), |boxPair (x.val i) (y.val i) s t| ≤ ε

omit [∀ i, DecidableEq (I i)] in
lemma RectSmall.symm {x y : Seq (Mats I I)} (h : RectSmall x y) : RectSmall y x := by
  intro ε he
  filter_upwards [h ε he] with i hi s t
  rw [boxPair_comm]
  exact hi s t

lemma rect_pair (x y : Seq (Mats I I)) (s t : Sets I) :
    Tendsto (fun i => boxPair (x.val i) (y.val i) (s i) (t i))
      U (𝓝 ⟪rect s t (image x),image y⟫) := by
  rw [rect,ContinuousLinearMap.comp_apply,Maps.lift_image,Maps.lift_image]
  apply (image_inner _ y).congr'
  exact Eventually.of_forall fun i => (boxPair_eq _ _ _ _).symm

theorem rect_small (x y : Seq (Mats I I))
    (h : ∀ s t : Sets I, ⟪rect s t (image x),image y⟫ = 0) : RectSmall x y := by
  intro ε he
  let f (i : ℕ) (a : Finset (I i) × Finset (I i)) :=
    |boxPair (x.val i) (y.val i) a.1 a.2|
  choose a _ ha using fun i => univ.exists_max_image (f i) univ_nonempty
  have ht := (rect_pair x y (fun i => (a i).1) (fun i => (a i).2)).abs
  rw [h,abs_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds he)] with i hi s t
  exact (ha i (s,t) (mem_univ _)).trans hi

end Subthree.Frob
