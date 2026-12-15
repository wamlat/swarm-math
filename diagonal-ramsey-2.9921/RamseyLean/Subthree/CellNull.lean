import Subthree.CellCondition

/-! A cell of zero limiting probability contributes no boundedly weighted moment to the limiting tensor space. -/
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

def total (h : HasMoments μ x) (E : Event W) : Space (Cols I) :=
  image (h.weighted (indicator E))

def average (h : HasMoments μ x) (E : Event W) : Space (Cols I) :=
  (prob μ E)⁻¹ • total h E

variable {E : Event W} (h : HasMoments μ x)

theorem null_weighted (hp : prob μ E = 0) (f : Mask W) :
    image (h.weighted (restrict E f)) = 0 := by
  obtain ⟨M,hM⟩ := f.bound
  let z := h.weighted (restrict E f)
  have hle : ⟪image z,image z⟫^2 ≤ (M^2 * prob μ E) * second μ x z := by
    apply le_of_tendsto_of_tendsto ((h.test z (restrict E f)).pow 2)
      (((prob_lim μ E).const_mul (M^2)).mul (h.second_limit z))
    filter_upwards [hM] with i hi
    have he := masked_cs (μ i) (mark E i) (fun w => ⟪z.val i,x i w⟫) (f.f i) hi
    have hm (w) : mark E i w ^ 2 = mark E i w := by unfold mark; split <;> norm_num
    simp only [hm,← mul_assoc,mul_comm (f.f i _) (mark E i _)] at he
    exact he
  rw [hp,mul_zero,zero_mul] at hle
  exact inner_self_eq_zero.mp (Tensor.sq_zero hle)

lemma total_null (hp : prob μ E = 0) : total h E = 0 := by
  have he : restrict E (Mask.unit W) = indicator E := by
    simp [restrict,Mask.unit,indicator]
  rw [total,← he]
  exact null_weighted h hp _

lemma recover (E : Event W) : prob μ E • average h E = total h E := by
  rcases (prob_nn μ E).eq_or_lt with he|he
  · rw [total_null h he.symm,← he,zero_smul]
  rw [average,smul_inv_smul₀ he.ne']


end Cells

end Subthree.Frob
