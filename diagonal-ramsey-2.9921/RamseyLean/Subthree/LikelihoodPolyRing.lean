import Subthree.LikelihoodPolyFamily

/-! Sums, products and natural powers have finite expansions with continuous coefficients. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}

lemma Poly.add (hf : Poly f) (hg : Poly g) : Poly (fun s τ u => f s τ u + g s τ u) := by
  obtain ⟨A,_,ds,c,hc,he⟩ := hf
  obtain ⟨B,_,es,d,hd,hg⟩ := hg
  refine ⟨A ⊕ B,inferInstance,Sum.elim ds es,Sum.elim c d,?_,?_⟩
  · rintro (i|i)
    · exact hc i
    exact hd i
  intro s τ u
  dsimp only
  rw [he,hg,Fintype.sum_sum_type]
  rfl

lemma Poly.mul (hf : Poly f) (hg : Poly g) : Poly (fun s τ u => f s τ u * g s τ u) := by
  obtain ⟨A,_,ds,c,hc,he⟩ := hf
  obtain ⟨B,_,es,d,hd,hg⟩ := hg
  refine ⟨A × B,inferInstance,fun z => ds z.1 ++ es z.2,fun z r => c z.1 r * d z.2 r,
    fun z => (hc z.1).mul (hd z.2),?_⟩
  intro s τ u
  dsimp only
  rw [he,hg,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [List.map_append,List.prod_append,mul_mul_mul_comm]

lemma Poly.sub (hf : Poly f) (hg : Poly g) : Poly (fun s τ u => f s τ u - g s τ u) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((Poly.fixed (-1)).mul hg)

lemma Poly.pow (hf : Poly f) (p : ℕ) : Poly (fun s τ u => (f s τ u)^p) := by
  induction p with
  | zero => simpa only [pow_zero] using Poly.fixed 1
  | succ p ih => simp only [pow_succ]; exact ih.mul hf

end Chaos

end Subthree.Frob.Residual.Retain
