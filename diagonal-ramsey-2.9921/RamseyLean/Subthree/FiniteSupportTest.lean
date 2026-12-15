import Subthree.RowOperator

/-! Testing a finite sum of projected products only requires
recovery of finitely many of the second factors. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Generator
variable {G : Set (Generator I J n)}

def Recovers (E : Projector I) (s : Finset ↥G) :=
  ∀ A ∈ s, E.left J A.val.elem = A.val.elem

theorem finite_test {x : Space (Mats I I)} (hx : x ∈ Submodule.span ℝ (factors G)) :
    ∃ s : Finset ↥G, ∀ E : Projector I, Recovers E s → ∀ D : RowOp I n,
      ⟪x,D.elem-E.right I D.elem⟫ = 0 := by
  classical
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨X,_,Y,hy,rfl⟩ := hv
    refine ⟨{⟨Y,hy⟩},fun E he D => ?_⟩
    have hh : E.left J Y.elem = Y.elem := he ⟨Y,hy⟩ (mem_singleton_self _)
    rw [inner_sub_right,← D.times_elem,D.pair,(D.times E).pair,D.times_act,hh,sub_self]
  | zero => exact ⟨∅,fun _ _ _ => inner_zero_left _⟩
  | add _ _ _ _ hu hv =>
    obtain ⟨s,hs⟩ := hu
    obtain ⟨t,ht⟩ := hv
    refine ⟨s ∪ t,fun E he D => ?_⟩
    have h₁ : Recovers E s := fun B hb => he B (mem_union_left t hb)
    have h₂ : Recovers E t := fun B hb => he B (mem_union_right s hb)
    rw [inner_add_left,hs _ h₁,ht _ h₂,add_zero]
  | smul _ _ _ hu =>
    obtain ⟨s,hs⟩ := hu
    exact ⟨s,fun E he D => by rw [real_inner_smul_left,hs E he D,mul_zero]⟩

lemma finite_approx {x : Space (Mats I I)} (hx : x ∈ generated G)
    {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset ↥G, ∀ E : Projector I, Recovers E s → ∀ D : RowOp I n,
      ⟪x,D.elem-E.right I D.elem⟫ ≤ ε*(2*‖D.elem‖) := by
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx _ he
  obtain ⟨s,hs⟩ := finite_test (G := G) hy
  refine ⟨s,fun E h D => ?_⟩
  rw [dist_eq_norm] at hd
  have hh : ⟪x,D.elem-E.right I D.elem⟫ = ⟪x-y,D.elem-E.right I D.elem⟫ := by
    rw [inner_sub_left,hs E h D,sub_zero]
  rw [hh,two_mul]
  exact (_root_.le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    ((norm_inner_le_norm _ _).trans (mul_le_mul hd.le
      ((norm_sub_le _ _).trans (add_le_add le_rfl (E.right_norm _))) (norm_nonneg _) he.le)))

end Generator
end Subthree.Frob
