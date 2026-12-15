import Subthree.GeneratorVector

/-! Select genuine orthogonal projections representing the limit.
The selected projections recover the generator as a Hilbert vector. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]

namespace Support

variable {A : Generator I J n} (S : Support A)
variable (k : ℕ → ℕ)

def family (A : Generator I J n) (k : ℕ → ℕ) : Projector I where
  P i := (spec (A := A) i).E (step (k i))
  proj i := (spec (A := A) i).isProj _

include S in
lemma recovery_bound :
    ∀ᶠ i in U, ‖A.vector.val i - (family A k).P i * A.vector.val i‖ ≤
      S.C*√(step (k i)) := by
  filter_upwards [S.valid,S.grows.eventually (eventually_gt_atTop (0:ℕ))] with i hi hp
  have hx : 0 < (n i:ℝ) := by exact_mod_cast hp
  have hs := Real.sqrt_pos.mpr hx
  let s := spec (A := A) i
  have he := s.recover hx (step_pos (k i)) hi.2.1 hi.2.2
  change ‖(√(n i:ℝ))⁻¹ • A.T i - s.E (step (k i)) * ((√(n i:ℝ))⁻¹ • A.T i)‖ ≤ _
  rw [Matrix.mul_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),
    inv_mul_le_iff₀ hs,mul_comm]
  rwa [Matrix.sub_mul,Matrix.one_mul] at he

include S in
theorem recovers (hk : Tendsto k U atTop) : (family A k).left J A.elem = A.elem := by
  have ht := (step_limit.comp hk).sqrt.const_mul S.C
  rw [Real.sqrt_zero,mul_zero] at ht
  symm
  rw [Generator.elem,Projector.left,Maps.lift_image,image_eq]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => dist_nonneg
  filter_upwards [S.recovery_bound k] with i hi
  rw [dist_eq_norm]
  exact hi

theorem select_projection :
    ∃ (E : Projector I) (x : Seq (Mats I I)),
      (∀ i, x.val i = (n i:ℝ)⁻¹ • E.P i) ∧ E.left J A.elem = A.elem ∧
      Tendsto (fun m => image (S.u m)) atTop (𝓝 (image x)) := by
  obtain ⟨w,hu,hv⟩ := S.convergence
  obtain ⟨k,x,hk,_,hx,ht⟩ := Ultra.diagonal hv.cauchySeq
    (fun _ _ => True) (fun _ => Eventually.of_forall fun _ => trivial)
  refine ⟨family A k,x,fun i => hx i,S.recovers k hk,?_⟩
  rwa [tendsto_nhds_unique ht hv]

end Support
end Subthree.Frob
