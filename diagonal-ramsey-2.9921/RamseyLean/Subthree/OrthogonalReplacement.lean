import Subthree.CompressProjection

/-! Orthogonal projection representatives can be made exactly
orthogonal at every index, keeping the same normalized elements. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma projection_cross {E F : Matrix I I ℝ} (he : IsProj E) (hf : IsProj F) (t : ℝ) :
    ‖t • (E*F)‖^2 = ⟪t • E,t • F⟫ := by
  have h := cross E F
  rw [hf.symm,he.gram,hf.square] at h
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,h,real_inner_smul_left,
    real_inner_smul_right,sq,mul_assoc]

end Subthree.Frob
end
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Projector
variable (E F : Projector I)

def Represents (n : ℕ → ℕ) (x : Seq (Mats I I)) := ∀ i, x.val i = (n i:ℝ)⁻¹ • E.P i

lemma overlap {x y : Seq (Mats I I)} (he : E.Represents n x) (hf : F.Represents n y)
    (ho : ⟪image x,image y⟫ = 0) :
    Tendsto (fun i => ‖(n i:ℝ)⁻¹ • (E.P i * F.P i)‖) U (𝓝 0) := by
  have h := (image_inner x y).sqrt
  rw [ho,Real.sqrt_zero] at h
  apply h.congr'
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [he,hf,← projection_cross (E.proj i) (F.proj i),Real.sqrt_sq (norm_nonneg _)]

variable [∀ i, DecidableEq (I i)]

theorem replace {x y : Seq (Mats I I)} (he : E.Represents n x) (hf : F.Represents n y)
    (ho : ⟪image x,image y⟫ = 0) :
    ∃ (R : Projector I) (z : Seq (Mats I I)), R.Represents n z ∧
      (∀ i, E.P i * R.P i = 0) ∧ image z = image y := by
  choose P hp hq hr using fun i => (E.proj i).disjoin (F.proj i)
  let v i := (n i:ℝ)⁻¹ • P i
  have ht := (E.overlap F he hf ho).const_mul 4
  rw [mul_zero] at ht
  have hd : Tendsto (fun i => dist (v i) (y.val i)) U (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact Eventually.of_forall fun _ => dist_nonneg
    filter_upwards with i
    rw [hf,dist_eq_norm]
    unfold v
    rw [← smul_sub,norm_smul,norm_smul,mul_left_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (hr i) (norm_nonneg _)
  have hc : Controlled v := by
    obtain ⟨C,hc⟩ := y.controlled.bound
    apply Controlled.of_bound (C := 1+C)
    filter_upwards [hc,hd.eventually (ge_mem_nhds zero_lt_one)] with i hi hj
    rw [← dist_zero_right]
    exact (dist_triangle _ (y.val i) _).trans (add_le_add hj ((dist_zero_right _).trans_le hi))
  exact ⟨⟨P,hp⟩,Ultra.Seq.mk v hc,fun _ => rfl,hq,(image_eq _ _).mpr hd⟩

end Projector
end Subthree.Frob
