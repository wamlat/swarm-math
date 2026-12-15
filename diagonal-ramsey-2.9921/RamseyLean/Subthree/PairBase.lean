import Subthree.PairSpace

/-! A two-slot weighted moment is itself a single-pair product.
The singleton weighted moment vanishes under the directional hypothesis. -/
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

variable {μ T} (h : HasMoments μ T)

omit [∀ i, Fintype (W i)] [∀ i, Fintype (I i)] [DecidableEq A] in
lemma pair_read (T : ∀ i, W i → Vec (I i)) (e : Bool × Unit ≃ A)
    (i : ℕ) (w : W i) (t : A → I i) :
    rowPower Bool T i w (fun b => t (e (b,()))) () = rowPower A T i w t () := by
  have hv := congrArg (fun z : Vec (A → I i) => z t ()) (blocks_word e (T i w))
  simp only [blocks_apply,Fintype.prod_unique] at hv
  exact hv

lemma pair_single (e : Bool × Unit ≃ A) (f : Mask W) :
    pairedVector h e (fun _ => f) = mass A h f := by
  apply Ultra.Seq.ext
  intro i
  ext t
  change (∏ d : Unit, moment (μ i) (rowPower Bool T i) (f.f i)
    (fun b => t (e (b,d))) ()) = moment (μ i) (rowPower A T i) (f.f i) t ()
  rw [Fintype.prod_unique]
  change moment _ _ _ (fun b => t (e (b,()))) () = _
  simp only [moment,meanVec,Matrix.sum_apply,Matrix.smul_apply,pair_read T e]

theorem base_one (hd : Diffuse μ T) (ha : Fintype.card A = 1) : Captured h A := by
  intro f
  rw [hd.mass_zero h ha]
  exact (pairs h A).zero_mem

theorem base_two (ha : Fintype.card A = 2) : Captured h A := by
  intro f
  let e : Bool × Unit ≃ A := Fintype.equivOfCardEq (by simp [ha])
  rw [← pair_single h e]
  exact paired_member h e _

end Tensor
end Subthree.Frob
