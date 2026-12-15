import Subthree.TensorSections

/-! The second product only needs to factor through two groups of
coordinates. Its norm absorbs both remaining factors. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
namespace Tensor

variable {M : Type} [Fintype M]

lemma second_norm (e : (I × J) × (K × L) ≃ M) (y : Vec M)
    (C : Matrix I K ℝ) (D : Matrix J L ℝ)
    (hy : ∀ i j k l, y (e ((i,j),(k,l))) () = C i k * D j l) :
    ‖y‖ = ‖C‖ * ‖D‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), squares, ← e.sum_comp,
    mul_pow, norm_square, norm_square]
  simp only [Fintype.sum_prod_type,hy,mul_pow,sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

omit [Fintype I] [Fintype J] in
lemma factors_matrix {S : Type} (u : S → ℝ) (a : S → I × J)
    (h : u.FactorsThrough a) : ∃ C : Matrix I J ℝ, ∀ t, u t = C (a t).1 (a t).2 := by
  refine ⟨Matrix.of (fun i j => Function.extend a u (fun _ => 0) (i,j)),fun t => ?_⟩
  exact (h.extend_apply (fun _ => 0) t).symm

lemma factor_test (e : (I × J) × (K × L) ≃ M) (x y : Vec M)
    (A : Matrix I J ℝ) (B : Matrix K L ℝ)
    (hx : ∀ i j k l, x (e ((i,j),(k,l))) () = A i j * B k l)
    (u v : M → ℝ) (hy : ∀ a, y a () = u a * v a)
    (hu : ∀ i k j l j' l', u (e ((i,j),(k,l))) = u (e ((i,j'),(k,l'))))
    (hv : ∀ j l i k i' k', v (e ((i,j),(k,l))) = v (e ((i',j),(k',l))))
    {c : ℝ} (hc : 0 ≤ c) (ha : Op A c) :
    |⟪x,y⟫| ≤ c * (‖B‖ * ‖y‖) := by
  obtain ⟨C,hC⟩ := factors_matrix (u ∘ e) (fun t => (t.1.1,t.2.1)) (by
    rintro ⟨⟨i,j⟩,k,l⟩ ⟨⟨a,b⟩,d,f⟩ h
    change (i,k) = (a,d) at h
    cases h
    exact hu _ _ _ _ _ _)
  obtain ⟨D,hD⟩ := factors_matrix (v ∘ e) (fun t => (t.1.2,t.2.2)) (by
    rintro ⟨⟨i,j⟩,k,l⟩ ⟨⟨a,b⟩,d,f⟩ h
    change (j,l) = (b,f) at h
    cases h
    exact hv _ _ _ _ _ _)
  have ht (i j k l) : y (e ((i,j),(k,l))) () = C i k * D j l := by
    rw [hy]
    exact congrArg₂ (· * ·) (hC _) (hD _)
  rw [second_norm e y C D ht,← mul_assoc ‖B‖]
  exact crossed e x y A B C D hx ht hc ha

end Tensor
end Subthree.Frob
