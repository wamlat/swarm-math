import Subthree.AllCrossing

/-! Return a rectangular test to the tensor coordinates and factor a function that depends on disjoint slots. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Retain
variable {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix I J ℝ} {Y : Matrix J K ℝ} {A : Matrix I J ℝ} {Z : Matrix K L ℝ}

variable {A B C₀ D₀ : Type}
  {ι κ : D₀ → Type}

variable {E H : Type} {G : Matrix J K ℝ}

def fold (e : I × J ≃ K) (F : Matrix I J ℝ) : Vec K :=
  Tensor.vec fun k => F (e.symm k).1 (e.symm k).2

omit [Fintype I] [Fintype J] [Fintype K] in
lemma flat_fold (e : I × J ≃ K) (F : Matrix I J ℝ) : flat e (fold e F) = F := by
  ext i j
  simp [fold,flat,Tensor.vec]

omit [Fintype I] [Fintype J] [Fintype K] in
lemma fold_flat (e : I × J ≃ K) (x : Vec K) : fold e (flat e x) = x := by
  ext i u
  cases u
  simp [fold,flat,Tensor.vec]

lemma fold_norm (e : I × J ≃ K) (F : Matrix I J ℝ) : ‖fold e F‖ = ‖F‖ := by
  rw [← flat_norm e,flat_fold]

omit [Fintype I] in
lemma as_product {v : Vec (A → I)} {p : A → Prop} [DecidablePred p] (hv : Factors p v) :
    ∃ x y, v = box (splitBy p I) x y := by
  obtain ⟨u,w,h,hu,hw⟩ := hv
  let l := fun t : A → I => fun a : Pos p => t a
  let r := fun t : A → I => fun a : Neg p => t a
  have ht : u.FactorsThrough l := fun i j he =>
    hu i j (fun a ha => congrFun he ⟨a,ha⟩)
  have hs : w.FactorsThrough r := fun i j he =>
    hw i j (fun a ha => congrFun he ⟨a,ha⟩)
  refine ⟨Tensor.vec (Function.extend l u (fun _ => 0)),
    Tensor.vec (Function.extend r w (fun _ => 0)),?_⟩
  ext t q
  cases q
  exact (h t).trans (congrArg₂ (· * ·) (ht.extend_apply (fun _ => 0) t).symm (hs.extend_apply (fun _ => 0) t).symm)

end Retain

end Residual

end Subthree.Frob
