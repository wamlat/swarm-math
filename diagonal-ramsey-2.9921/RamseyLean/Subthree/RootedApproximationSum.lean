import Subthree.RootedApproximation

/-! Uniform approximability is preserved by differences and finite sums. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells
variable {P Q L : Level W} {t : Q.Label → P.Label} {a b c d M N ε : ℝ}
variable {H F G : Table W}

theorem Approximated.sub (h : Approximated μ H) (g : Approximated μ G) :
    Approximated μ (fun P a b => H P a b - G P a b) := by
  obtain ⟨r,hr,h⟩ := h
  obtain ⟨s,hs,g⟩ := g
  refine ⟨fun P => r P + s P,by simpa only [zero_add] using hr.add hs,?_⟩
  intro P Q hp V hV
  have he (A B : Table W) : cross μ P V Q (fun i j => A Q i j - B Q i j) =
      cross μ P V Q (A Q) - cross μ P V Q (B Q) := by
    simp only [cross,rectangle,mul_sub,sum_sub_distrib]
  have hf : test μ P V (fun i j => H P i j - G P i j) =
      test μ P V (H P) - test μ P V (G P) := by
    simp only [test,Weights.avg,mul_sub,sum_sub_distrib]
  rw [he H G,hf,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (h hp V hV) (g hp V hV))

omit [Fintype A] [DecidableEq A] in
theorem approx_sum (f : A → Table W) (s : Finset A) (hf : ∀ a, Approximated μ (f a)) :
    Approximated μ (fun P i j => ∑ a ∈ s, f a P i j) := by
  choose r hr h using hf
  have hv := tendsto_finsetSum s (fun a _ => hr a)
  simp only [sum_const_zero] at hv
  refine ⟨_,hv,?_⟩
  intro P Q hp V hV
  obtain ⟨t,ht⟩ := (show Q.Finer P from hp)
  rw [cross_eq ht]
  have he (P : Level W) (V : P.Label → P.Label → ℝ) :
      test μ P V (fun i j => ∑ a ∈ s, f a P i j) = ∑ a ∈ s, test μ P V (f a P) := by
    simp only [test,Weights.avg,mul_sum]
    rw [sum_comm (s := s)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he,he,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [← cross_eq ht]
  exact h i hp V hV

end Subthree.Frob.Tensor.Rooted
