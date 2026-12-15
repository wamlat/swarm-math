import Subthree.NormalizedCut

/-! Normalized cutoffs for a sequence of generators. A finite
coordinate support with at most a constant times n squared coordinates
gives the Frobenius bound in the support hypothesis. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]

structure Support (A : Generator I J n) where
  grows : Tendsto n U atTop
  C : ℝ
  F : ∀ i, Mats J J i
  valid : ∀ᶠ i in U, (F i)ᵀ = F i ∧ A.T i * F i = A.T i ∧ ‖F i‖ ≤ C*(n i:ℝ)

namespace Support
variable {A : Generator I J n} (S : Support A)

def spec (i : ℕ) : Spectrum (A.T i) (n i:ℝ) :=
  Classical.choice (spectrum _ (Nat.cast_nonneg _))

lemma bound (m : ℕ) :
    ∀ᶠ i in U, ‖(spec (A := A) i).normalized (step m)‖ ≤ S.C ∧
      ‖(spec (A := A) i).projected (step m)‖ ≤ S.C := by
  filter_upwards [S.valid,S.grows.eventually (eventually_gt_atTop (0:ℕ))] with i h hi
  exact Spectrum.normalized_bound _ (by positivity) (step_pos m) h.1 h.2.1 h.2.2

def u (m : ℕ) : Seq (Mats I I) :=
  Ultra.Seq.mk _ (Controlled.of_bound (C := S.C) ((S.bound m).mono fun _ h => h.1))

def v (m : ℕ) : Seq (Mats I I) :=
  Ultra.Seq.mk _ (Controlled.of_bound (C := S.C) ((S.bound m).mono fun _ h => h.2))

lemma u_bound (m : ℕ) : ‖image (S.u m)‖ ≤ S.C :=
  le_of_tendsto (image_norm _) ((S.bound m).mono fun _ h => h.1)

lemma increment (m l : ℕ) (h : m ≤ l) :
    ‖image (S.u l)-image (S.u m)‖^2 ≤ ‖image (S.u l)‖^2 - ‖image (S.u m)‖^2 := by
  simp only [← dist_eq_norm]
  apply le_of_tendsto_of_tendsto ((image_dist _ _).pow 2)
    (((image_norm _).pow 2).sub ((image_norm _).pow 2))
  refine Eventually.of_forall fun i => ?_
  simp only [dist_eq_norm]
  exact (spec (A := A) i).normalized_increment (step_pos l) (step_le h)

lemma error (m : ℕ) :
    ‖image (S.u (m+1))-image (S.v (m+1))‖^2 ≤
      4 * ‖image (S.u (m+1))-image (S.u m)‖^2 := by
  simp only [← dist_eq_norm]
  apply le_of_tendsto_of_tendsto ((image_dist _ _).pow 2) (((image_dist _ _).pow 2).const_mul 4)
  refine Eventually.of_forall fun i => ?_
  simp only [dist_eq_norm]
  exact (spec (A := A) i).normalized_error m

theorem convergence :
    ∃ w : Space (Mats I I), Tendsto (fun m => image (S.u m)) atTop (𝓝 w) ∧
      Tendsto (fun m => image (S.v m)) atTop (𝓝 w) :=
  cutoff_limit S.u_bound S.increment S.error

end Support
end Subthree.Frob
