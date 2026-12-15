import Subthree.CovarianceOperator

/-! Identify a weighted two-slot tensor with the covariance matrix,
including its Hilbert norm and its operator bound on the correct scale. -/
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

def covariance (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i)) (f : Mask W) (i : ℕ) :=
  cov (μ i) (x i) (f.f i)

lemma mass_read (A : Type) [Fintype A] [DecidableEq A] (h : HasMoments μ x)
    (f : Mask W) (i : ℕ) (t : A → I i) :
    (mass A h f).val i t () = (μ i).mean
      (fun w => f.f i w * ∏ a, x i w (t a) ()) := by
  change moment (μ i) (rowPower A x i) (f.f i) t () = _
  simp only [moment,meanVec,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Weights.mean,
    rowPower,tensors,word,Tensor.vec,Matrix.of_apply,same]

lemma covariance_read (h : HasMoments μ x) (f : Mask W) (i : ℕ) (t : Bool → I i) :
    (mass Bool h f).val i t () = covariance μ x f i (t false) (t true) := by
  rw [mass_read,covariance,cov_entry]
  simp only [Fintype.prod_bool,mul_comm (x i _ (t true) ()) (x i _ (t false) ())]

lemma covariance_norm (h : HasMoments μ x) (f : Mask W) (i : ℕ) :
    ‖covariance μ x f i‖ = ‖(mass Bool h f).val i‖ := by
  rw [← flat_norm (Equiv.boolArrowEquivProd (I i)).symm]
  congr 1
  ext a b
  exact (covariance_read h f i ((Equiv.boolArrowEquivProd (I i)).symm (a,b))).symm

lemma Family.scaled (hx : Family μ n x) (f : Mask W) :
    Single n (fun i => √(n i:ℝ) • covariance μ x f i) := by
  obtain ⟨k,C,hk⟩ := hx
  obtain ⟨D,hd⟩ := f.bound
  have hc := zero_le_one.trans hk.exists.choose_spec.one
  refine ⟨fun i => by rw [Matrix.transpose_smul,covariance,cov_symm],
    ⟨|D| * C,by positivity,?_⟩,⟨k,hk.mono fun i hi => cov_supported hi.support _ _⟩⟩
  filter_upwards [hk,hd] with i hi hu
  exact hi.scaled (f.f i) (abs_nonneg D) (fun w => (hu w).trans (le_abs_self _))

end Quad
end Subthree.Frob
