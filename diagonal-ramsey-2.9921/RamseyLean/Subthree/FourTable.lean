import Subthree.FourPatterns

/-! Read a four-slot tensor as a matrix with the first two slots
labelling the row. The identification preserves the Hilbert norm. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

def table (I : Type) : ((I × I) × (I × I)) ≃ (Four → I) where
  toFun z p := if p.1 then (if p.2 then z.2.2 else z.2.1) else
    (if p.2 then z.1.2 else z.1.1)
  invFun t := ((t p₀,t p₁),(t p₂,t p₃))
  left_inv _ := rfl
  right_inv t := by
    funext ⟨a,b⟩
    cases a <;> cases b <;> rfl

omit [Fintype I] in
lemma table_prod (z : (I × I) × (I × I)) (x : Vec I) :
    (∏ a, x (table I z a) ()) =
      (x z.1.1 () * x z.1.2 ()) * (x z.2.1 () * x z.2.2 ()) := by
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  change x z.2.2 () * x z.2.1 () * (x z.1.2 () * x z.1.1 ()) = _
  ring

omit [Fintype I] in
lemma edge_read (z : Four → I) (M : Matrix I I ℝ) (hm : Mᵀ = M)
    {a b p q : Four} (h : Edge a b p q) : M (z a) (z b) = M (z p) (z q) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact congrArg (fun m : Matrix I I ℝ => m (z b) (z a)) hm

omit [Fintype I] in
lemma gram_entry (μ : Weights W) (x : W → Vec I) (a b c d : I) :
    ((features μ x x)ᵀ * features μ x x) (a,b) (c,d) =
      μ.mean (fun w => (x w a () * x w b ()) * (x w c () * x w d ())) := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,feature_entry,Weights.mean]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (μ.nonneg _)]

end Quad
end Subthree.Frob
