import Subthree.EvaluationMoments

/-! Uniform even moments of the Gram kernel suffice for bounded
evaluation moments. No pointwise row length assumption is used. -/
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

def HasMoments := ∀ s : ℕ, Bounded (fun i => gramMoment (μ i) (T i) (2*s))

lemma bounded_square {f g : ℕ → ℝ} (hg : Bounded g) (h : ∀ᶠ i in U, f i ^ 2 ≤ g i) :
    Bounded f := by
  obtain ⟨b,hb⟩ := hg
  refine ⟨√b,?_⟩
  filter_upwards [h,hb] with i hi hbi
  calc
    _ = √(f i ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt (hi.trans ((le_abs_self _).trans hbi))

variable {μ T}

lemma HasMoments.evaluation (h : HasMoments μ T) (z : Seq (Cols I)) (s : ℕ) :
    Bounded (fun i => Tensor.evaluation (μ i) (T i) (z.val i) (2*s)) := by
  have hu := of_limit (((image_norm z).pow (2*s)).pow 2)
  exact bounded_square (hu.mul (h s))
    (Eventually.of_forall fun i => evaluation_bound (μ i) (T i) (z.val i) _)

lemma HasMoments.power (h : HasMoments μ T) (s : ℕ) :
    Controlled (H := fun i => Vec (Fin (2*s) → I i))
      (fun i => powerMean (μ i) (T i) (2*s)) := by
  exact bounded_square (h s)
    (Eventually.of_forall fun i => (power_square (μ i) (T i) _).le)

def second (μ : ∀ i, Weights (W i)) (T : ∀ i, W i → Vec (I i)) (z : Seq (Cols I)) :=
  limit fun i => evaluation (μ i) (T i) (z.val i) 2

lemma HasMoments.second_limit (h : HasMoments μ T) (z : Seq (Cols I)) :
    Tendsto (fun i => Tensor.evaluation (μ i) (T i) (z.val i) 2) U
      (𝓝 (second μ T z)) := (h.evaluation z 1).converges

lemma HasMoments.second_nonneg (h : HasMoments μ T) (z : Seq (Cols I)) :
    0 ≤ second μ T z :=
  ge_of_tendsto' (h.second_limit z) (fun i => (μ i).mean_nonneg fun _ => sq_nonneg _)

end Tensor
end Subthree.Frob
