import Subthree.PolarPairing

/-! Products of separate vectors. In the weighted application the
vectors absorb a square root of their vertex mass. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

abbrev ScalarIndex (_ : ℕ) := Unit

abbrev VectorSpace (I : ℕ → Type) [∀ i, Fintype (I i)] := Seq (Mats I ScalarIndex)

lemma controlled_small (hn : Tendsto n U atTop) (x : Seq (Mats I J)) : Small n x.val :=
  ((image_norm x).pow 2).div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn)

lemma vector_control (x : VectorSpace I) : Controlled (gram x.val) := by
  obtain ⟨a,ha⟩ := x.controlled.bound
  apply Controlled.of_bound (C := a^2)
  filter_upwards [ha] with i hi
  apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) hi 2)
  rw [← gram_columns]
  let M : Matrix Unit Unit ℝ := gram x.val i
  have h : 0 ≤ M () () := by
    unfold M gram
    rw [col_norm]
    exact sum_nonneg fun _ _ => sq_nonneg _
  change ‖M‖ ≤ M.trace
  apply le_of_sq_le_sq _ (by simpa [Matrix.trace] using h)
  simp [norm_square,Matrix.trace]

def rankOne (x : VectorSpace I) (y : VectorSpace J) : Space (Mats I J) :=
  image (Ultra.Seq.mk _ (controlled_product (vector_control x) (vector_control y)))

lemma rankOne_zero (hn : Tendsto n U atTop) (x : VectorSpace I) (y : VectorSpace J) :
    project n (rankOne x y) = 0 :=
  small_product (controlled_small hn x) (controlled_small hn y) _
    (Eventually.of_forall fun _ => rfl)

def separate (I J : ℕ → Type) [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] :
    Submodule ℝ (Space (Mats I J)) :=
  (Submodule.span ℝ {v | ∃ x y, rankOne x y = v}).topologicalClosure

theorem separate_test {v : Space (Mats I J)} :
    v ∈ separate I J ↔
      ∀ z : Space (Mats I J), (∀ x y, ⟪rankOne x y,z⟫ = 0) → ⟪v,z⟫ = 0 := by
  rw [separate,← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
  constructor
  · intro h z hz
    apply h
    apply (Submodule.mem_orthogonal _ _).mpr
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x,y,rfl⟩ := hu
      exact hz x y
    | zero => exact inner_zero_left _
    | add _ _ _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
    | smul _ _ _ ha => rw [real_inner_smul_left,ha,mul_zero]
  intro h z hz
  apply h
  exact fun x y => (Submodule.mem_orthogonal _ _).mp hz _ (Submodule.subset_span ⟨x,y,rfl⟩)

end Subthree.Frob
