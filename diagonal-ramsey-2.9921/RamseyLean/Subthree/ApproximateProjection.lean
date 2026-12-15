import Subthree.FiniteSupportTest

/-! Uniform approximation of a finite family of projected row
operators by right multiplication with the same row projection. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Generator
variable (G : Set (Generator I J n))

def target (D : RowOp I n) := (generated G).starProjection D.elem

lemma target_mem (D : RowOp I n) : target G D ∈ generated G :=
  ((generated G).orthogonalProjectionOnto D.elem).property

lemma projection_error (E : Projector I) (D : RowOp I n)
    (h : E.right I D.elem ∈ generated G) :
    ‖target G D - E.right I D.elem‖^2 = ⟪target G D,D.elem-E.right I D.elem⟫ := by
  have h₁ : ⟪D.elem-target G D,target G D⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (target_mem G D)
  have h₂ : ⟪D.elem-target G D,E.right I D.elem⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ h
  have h₃ := E.right_self D.elem (E.right I D.elem)
  rw [E.right_idem,real_inner_self_eq_norm_sq] at h₃
  rw [inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm] at h₁
  rw [inner_sub_left] at h₂
  rw [norm_sub_sq_real,inner_sub_right]
  linarith only [h₁,h₂,h₃]

theorem required (D : RowOp I n) {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset ↥G, ∀ E : Projector I, Recovers E s →
      E.right I D.elem ∈ generated G → ‖target G D-E.right I D.elem‖ ≤ ε := by
  let c := 2*‖D.elem‖+1
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨s,hs⟩ := finite_approx (target_mem G D) (by positivity : 0 < ε^2/c)
  refine ⟨s,fun E h₁ h₂ => ?_⟩
  apply le_of_sq_le_sq _ he.le
  rw [projection_error G E D h₂]
  apply (hs E h₁ D).trans
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : 2*‖D.elem‖ ≤ c)
    (by positivity : 0 ≤ ε^2/c)).trans_eq (div_mul_cancel₀ _ hc.ne')

theorem family_required {B : Type} [Fintype B] (D : B → RowOp I n)
    {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset ↥G, ∀ E : Projector I, Recovers E s →
      ∀ j, E.right I (D j).elem ∈ generated G →
        ‖target G (D j)-E.right I (D j).elem‖ ≤ ε := by
  classical
  choose a ha using fun j => required G (D j) he
  refine ⟨univ.biUnion a,fun E h j => ha j E ?_⟩
  exact fun Y hy => h Y (mem_biUnion.mpr ⟨j,mem_univ _,hy⟩)

end Generator
end Subthree.Frob
