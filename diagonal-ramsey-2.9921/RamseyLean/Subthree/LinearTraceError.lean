import Subthree.TraceDistance

/-! Allow an error of order n in the trace norm before closure.
This is a linear condition and includes all bounded trace terms. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Quad
open Overlaps Tensor

variable {V W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {x y : ∀ i, W i → Vec (I i)}

variable [∀ i, DecidableEq (I i)]

lemma zero_coeff (F : Coeff I) : (fun i => (0 : Mats I I i)) ∈ F.carrier := by
  simpa only [zero_smul] using F.scale 0 F.unit

lemma nuclear_zero (V : Type) [Fintype V] : nuclear (0 : Matrix V V ℝ) ≤ 0 :=
  nuclear_le fun _ _ => by simp

def linearError (n : ℕ → ℕ) (F : Coeff I) : Submodule ℝ (∀ i, Mats I I i) where
  carrier := {Z | ∃ Y ∈ F.carrier, ∃ c : ℝ, ∀ᶠ i in U,
    nuclear ((n i:ℝ) • Z i - Y i) ≤ c * n i}
  zero_mem' := by
    refine ⟨_,zero_coeff F,0,Eventually.of_forall fun i => ?_⟩
    simpa only [Pi.zero_apply,smul_zero,sub_zero,zero_mul] using nuclear_zero (I i)
  add_mem' := by
    rintro X Z ⟨Y,hY,c,hc⟩ ⟨W,hW,d,hd⟩
    refine ⟨_,F.plus hY hW,c+d,?_⟩
    filter_upwards [hc,hd] with i hi hj
    rw [Pi.add_apply,smul_add,add_sub_add_comm,add_mul]
    exact (nuclear_add _ _).trans (add_le_add hi hj)
  smul_mem' := by
    rintro r X ⟨Y,hY,c,hc⟩
    refine ⟨_,F.scale r hY,|r| * c,?_⟩
    filter_upwards [hc] with i hi
    rw [Pi.smul_apply,smul_comm (n i:ℝ) r,← smul_sub,mul_assoc]
    exact (nuclear_smul _ _).trans (mul_le_mul_of_nonneg_left hi (abs_nonneg _))

def traceSpan (n : ℕ → ℕ) (F : Coeff I) : Submodule ℝ (Space (Mats I I)) :=
  ((linearError n F).comap (values I)).map (Ultra.quotient _)

lemma traceSpan_of {F : Coeff I} {z : Seq (Mats I I)} (h : z.val ∈ linearError n F) :
    image z ∈ traceSpan n F := ⟨z,h,rfl⟩

end Quad
end Subthree.Frob
