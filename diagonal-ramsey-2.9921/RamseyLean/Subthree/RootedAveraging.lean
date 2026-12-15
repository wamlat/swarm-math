import Subthree.RootedMixedMoment

/-! Averaging the projected and unprojected cell vectors over visible events. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells
variable (X Y : Side μ I A) (e : B ⊕ C ≃ A) (T S : Event W) (P : Level W)

def sumOver (μ : ∀ i, Weights (W i)) (T : Event W) (P : Level W) (z : P.Label → Rows I) :=
  ∑ a, P.integral μ (Cells.indicator T) a • z a

lemma Side.sum_test {f : P.Label → ℝ} (hf : visible T P f) (z : Seq (Slots A I)) :
    ⟪image z,sumOver μ T P (X.value P)⟫ = ⟪image z,X.mass T⟫ := by
  have hv (a : ℝ) (i : ℕ) : (a • z).val i = a • z.val i := rfl
  have ht := P.vector_lim X.full fun a => f a • z
  simp only [hv,Ultra.image_smul,real_inner_smul_left] at ht
  have hm := X.full.test z (Cells.indicator T)
  unfold visible at hf
  simp only [Cells.indicator,hf] at hm
  simp only [sumOver,inner_sum,real_inner_smul_right,visible_mass T P hf,mul_assoc]
  exact tendsto_nhds_unique ht hm

lemma Side.sum_value {f : P.Label → ℝ} (hf : visible T P f) :
    sumOver μ T P (X.value P) = X.mass T := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  obtain ⟨z,hz⟩ := representative (sumOver μ T P (X.value P) - X.mass T)
  rw [← hz,show ⟪image z,image z⟫ = _ from congrArg (fun x => ⟪image z,x⟫) hz,
    inner_sub_right,X.sum_test T P hf,sub_self]

lemma Side.sum_core {f : P.Label → ℝ} (hf : visible T P f) :
    sumOver μ T P (X.core P) = prim A I (X.mass T) := by
  rw [← X.sum_value T P hf]
  simp only [sumOver,core,map_sum,map_smul]

end Subthree.Frob.Tensor.Rooted
