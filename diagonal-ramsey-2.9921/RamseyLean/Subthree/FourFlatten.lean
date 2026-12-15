import Subthree.FourTable

/-! The limiting four-slot flattening sends the unweighted moment
to the Gram matrix of the quadratic feature operator. -/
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

def flattenFour (I : ℕ → Type) [∀ i, Fintype (I i)] :
    Maps (Slots Four I) (Mats (IJ I) (IJ I)) where
  A i :=
    { toFun := flat (table (I i))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  C := 1
  nn := zero_le_one
  bound := Eventually.of_forall fun i z => (flat_norm (table (I i)) z).le.trans_eq (one_mul _).symm

lemma flatten_gram (h : HasMoments μ x) (i : ℕ) :
    ((flattenFour I).sectionMap (mass Four h (Mask.unit W))).val i =
      gram (matrix μ x x) i := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change (mass Four h _).val i (table (I i) ((a,b),(c,d))) () =
    ((features (μ i) (x i) (x i))ᵀ * features (μ i) (x i) (x i)) (a,b) (c,d)
  rw [mass_read,gram_entry]
  simp only [table_prod,Mask.unit,one_mul]

lemma paired_read {D : Type} [Fintype D] [DecidableEq D] (h : HasMoments μ x)
    (e : Bool × D ≃ Four) (f : D → Mask W) (u : Bool ≃ D) (i : ℕ)
    (t : Four → I i) :
    (pairedVector h e f).val i t () =
      covariance μ x (f (u false)) i (t (e (false,u false))) (t (e (true,u false))) *
      covariance μ x (f (u true)) i (t (e (false,u true))) (t (e (true,u true))) := by
  change (∏ d, (mass Bool h (f d)).val i (fun b => t (e (b,d))) ()) = _
  rw [← u.prod_comp,Fintype.prod_bool,mul_comm,covariance_read,covariance_read]

end Quad
end Subthree.Frob
