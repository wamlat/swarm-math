import Subthree.RowTests

/-! Tensor moments with bounded signed weights on rows. The bound
on weights need only hold eventually along the chosen ultrafilter. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

open Overlaps
variable {W : ℕ → Type} [∀ i, Fintype (W i)]
  (μ : ∀ i, Weights (W i)) (T : ∀ i, W i → Vec (I i))

structure Mask (W : ℕ → Type) where
  f : ∀ i, W i → ℝ
  bound : ∃ M : ℝ, ∀ᶠ i in U, ∀ w, |f i w| ≤ M

def Mask.signs (v : ∀ i, W i → ℝ) : Mask W where
  f i w := Observe.signOf (v i w)
  bound := ⟨1,Eventually.of_forall fun i w => by unfold Observe.signOf; split <;> norm_num⟩

def Mask.unit (W : ℕ → Type) : Mask W where
  f _ _ := 1
  bound := ⟨1,Eventually.of_forall fun _ _ => by norm_num⟩

lemma abs_gram (i : ℕ) :
    (μ i).avg (fun w v => |kernel (T i) w v|) ≤ 1 + gramMoment (μ i) (T i) 2 := by
  have h (w v : W i) : |kernel (T i) w v| ≤ 1 + (kernel (T i) w v)^2 := by
    nlinarith [sq_nonneg (|kernel (T i) w v| - 1),sq_abs (kernel (T i) w v)]
  exact ((μ i).avg_mono h).trans_eq (by rw [Weights.avg_add,Weights.avg_const,gramMoment])

variable {μ T}

lemma HasMoments.controlled (h : HasMoments μ T) (f : Mask W) :
    Controlled (H := Cols I) (fun i => moment (μ i) (T i) (f.f i)) := by
  obtain ⟨M,hM⟩ := f.bound
  have hb := of_limit (((h 1).converges.const_add 1).const_mul (M^2))
  apply bounded_square hb
  filter_upwards [hM] with i hi
  exact (moment_bound _ _ _ hi).trans
    (mul_le_mul_of_nonneg_left (abs_gram μ T i) (sq_nonneg _))

def HasMoments.weighted (h : HasMoments μ T) (f : Mask W) : Seq (Cols I) :=
  Ultra.Seq.mk (H := Cols I) _ (h.controlled f)

lemma HasMoments.test (h : HasMoments μ T) (z : Seq (Cols I)) (f : Mask W) :
    Tendsto (fun i => (μ i).mean fun w => f.f i w * ⟪z.val i,T i w⟫) U
      (𝓝 ⟪image z,image (h.weighted f)⟫) :=
  (image_inner z (h.weighted f)).congr'
    (Eventually.of_forall fun i => moment_test (μ i) (T i) (z.val i) (f.f i))

end Tensor
end Subthree.Frob
