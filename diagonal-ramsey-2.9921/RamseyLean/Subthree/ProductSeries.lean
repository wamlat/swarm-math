import Subthree.FeatureRoot

/-! The series of a finite product of independent coordinates factors, including on empty types. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

lemma mul_series {Ω Λ : Type} {f : Ω → ℝ} {g : Λ → ℝ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : Ω × Λ => f p.1*g p.2) (a*b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

lemma product_series (f : I → ℕ → ℝ) (s : I → ℝ) (h : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun k : I → ℕ => ∏ i, f i (k i)) (∏ i, s i) := by
  let P := fun (I : Type) [Fintype I] => ∀ (f : I → ℕ → ℝ) (s : I → ℝ),
    (∀ i, HasSum (f i) (s i)) → HasSum (fun k : I → ℕ => ∏ i, f i (k i)) (∏ i, s i)
  refine Fintype.induction_empty_option (P := P) ?_ ?_ ?_ I f s h
  · intro α β _ e ih f s h
    let _ := Fintype.ofEquiv β e.symm
    have he := ih (fun i => f (e i)) (fun i => s (e i)) fun i => h (e i)
    have he' := (Equiv.arrowCongr e.symm (Equiv.refl ℕ)).hasSum_iff.mpr he
    rw [← e.prod_comp s]
    convert he' using 1
    funext k
    exact (e.prod_comp (fun i => f i (k i))).symm
  · intro f s h
    simp
  · intro α _ ih f s h
    have hs := ih (fun i => f (some i)) (fun i => s (some i)) fun i => h (some i)
    have he := (Equiv.piOptionEquivProd (β := fun _ : Option α => ℕ)).hasSum_iff.mpr
      (mul_series (h none) hs)
    simp only [Fintype.prod_option]
    exact he


end Coupling

end Subthree.Frob
