import Subthree.GeneratorWeak

/-! Trace bounds are preserved by contractions on either side. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma TraceAt.right {A : Matrix I J ℝ} {D : Matrix J K ℝ} {c e : ℝ} (ha : TraceAt A c e)
    (hc : 0 ≤ c) (hd : Op D 1) : TraceAt (A*D) c e := by
  intro X hx
  rw [move_right]
  apply ha
  intro _ _ Y
  simpa only [mul_one] using Op.trans hx hc (Op.transpose hd zero_le_one) Y

lemma TraceAt.left {A : Matrix I J ℝ} {D : Matrix K I ℝ} {c e : ℝ} (ha : TraceAt A c e)
    (hd : Op D 1) : TraceAt (D*A) c e := by
  intro X hx
  rw [move_left]
  apply ha
  intro _ _ Y
  simpa only [one_mul] using Op.trans (Op.transpose hd zero_le_one) zero_le_one hx Y

lemma swap_pair (A : Matrix I J ℝ) (B : Matrix K J ℝ) (X : Matrix I L ℝ) (Y : Matrix K L ℝ) :
    ⟪A*Bᵀ,X*Yᵀ⟫ = ⟪Aᵀ*X,Bᵀ*Y⟫ := by
  rw [move_left,← Matrix.mul_assoc,real_inner_comm,move_right,Matrix.transpose_transpose]

end Subthree.Frob
end
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Generator

variable (A : Generator I J n) (B : Generator K J n) (X : Generator I L n) (Y : Generator K L n)

def Disjoint := TraceSmall n (fun i => (A.T i)ᵀ * X.T i)

lemma truncate_disjoint (h : A.Disjoint X) (m l : ℕ) : (A.trunc m).Disjoint (X.trunc l) := by
  intro ε he
  filter_upwards [h ε he] with i hi
  change TraceAt ((A.T i * A.cut m i)ᵀ * (X.T i * X.cut l i)) _ _
  rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (A.T i)ᵀ (X.T i)]
  exact (hi.right (by positivity) (X.cut_bound _ _)).left
    (Op.transpose (A.cut_bound _ _) zero_le_one)

lemma paired_orthogonal (h : A.Disjoint X) (m l : ℕ) :
    ⟪image (A.paired B m),image (X.paired Y l)⟫ = 0 := by
  let Z i := ((B.trunc m).T i)ᵀ * (Y.trunc l).T i
  have hm := (level_pos m).le
  have hl := (level_pos l).le
  have hop : ∀ᶠ i in U, Op (Z i) (level m * level l/(n i:ℝ)) :=
    Eventually.of_forall fun i => op_product hm (Nat.cast_nonneg _)
      (Op.transpose (B.truncated m i) (by positivity)) (Y.truncated l i)
  have ht := TraceSmall.pairing (A.truncate_disjoint X h m l) (mul_nonneg hm hl) hop
  apply tendsto_nhds_unique (image_inner _ _)
  exact ht.congr' (Eventually.of_forall fun i => (swap_pair _ _ _ _).symm)

theorem orthogonal (hn : Tendsto n U atTop) (h : A.Disjoint X) :
    ⟪project n (image (A.pair B)),project n (image (X.pair Y))⟫ = 0 := by
  have he (m : ℕ) : ⟪project n (image (X.pair Y)),image (A.paired B m)⟫ = 0 := by
    apply tendsto_nhds_unique (X.paired_weak Y hn _)
    exact (tendsto_const_nhds (x := (0:ℝ))).congr' (Eventually.of_forall fun l =>
      (A.paired_orthogonal B X Y h m l).symm.trans (real_inner_comm _ _))
  apply tendsto_nhds_unique (A.paired_weak B hn _)
  exact (tendsto_const_nhds (x := (0:ℝ))).congr' (Eventually.of_forall fun m =>
    (he m).symm.trans (real_inner_comm _ _))

end Generator
end Subthree.Frob
