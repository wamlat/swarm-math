import Subthree.CellEvents

/-! Conditioning on an internal event preserves absolute continuity and has eventually bounded density for positive limiting mass. -/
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

def condition (μ : ∀ i, Weights (W i)) (E : Event W) (i : ℕ) :=
  Classical.choose (Ent.densityLaw (μ i) (mark_nn E i))

lemma condition_density (μ : ∀ i, Weights (W i)) (E : Event W) (i : ℕ) :
    Ent.DensityLaw (μ i) (condition μ E i) (mark E i) :=
  Classical.choose_spec (Ent.densityLaw (μ i) (mark_nn E i))

lemma positive_density {E : Event W} (hp : 0 < prob μ E) :
    ∃ D, ∀ᶠ i in U, Ent.Density (condition μ E i) (μ i) D := by
  refine ⟨log (2/prob μ E),?_⟩
  filter_upwards [(prob_lim μ E).eventually (lt_mem_nhds (half_lt_self hp))] with i hi
  have hu : 1 ≤ 2/prob μ E := by
    rw [le_div_iff₀ hp,one_mul]
    exact (prob_le μ E).trans (by norm_num)
  refine ⟨Real.log_nonneg hu,?_⟩
  intro w
  rw [Real.exp_log (by positivity),div_mul_eq_mul_div,le_div_iff₀ hp]
  have he := mul_le_mul_of_nonneg_left hi.le ((condition μ E i).nonneg w)
  rw [← (condition_density μ E i).masses] at he
  linarith only [he,mul_le_of_le_one_right ((μ i).nonneg w) (mark_le E i w)]

omit [∀ i, Fintype (I i)] in
lemma vector_condition (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i))
    (E : Event W) (i : ℕ) :
    moment (μ i) (x i) (mark E i) =
      (μ i).mean (mark E i) • meanVec (condition μ E i) (x i) := by
  rw [moment,meanVec,meanVec,Finset.smul_sum]
  apply sum_congr rfl
  intro w _
  rw [smul_smul,smul_smul,(condition_density μ E i).masses,mul_comm]


end Cells

end Subthree.Frob
