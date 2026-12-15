import Subthree.LikelihoodLocalReading

/-! Only a fixed finite set of coordinates can affect a polynomial. A sum of their squares bounds the cost of leaving the box. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}

lemma Poly.finite_readings (hf : Poly f) :
    ∃ D : Finset ℕ, ∀ s τ u v, (∀ k ∈ D, u k = v k) → f s τ u = f s τ v := by
  obtain ⟨A,_,ds,c,hc,he⟩ := hf
  refine ⟨univ.biUnion fun i => (ds i).toFinset,?_⟩
  intro s τ u v hu
  rw [he,he]
  apply sum_congr rfl
  intro i _
  have ht : (ds i).map u = (ds i).map v := by
    exact List.map_congr_left fun k hk =>
      hu k (mem_biUnion.mpr ⟨i,mem_univ i,List.mem_toFinset.mpr hk⟩)
  rw [ht]

def readingEnergy (D : Finset ℕ) (u : ℕ → ℝ) := ∑ d ∈ D, (u d)^2

lemma reading_energy_poly (D : Finset ℕ) : Poly (fun _ _ u => readingEnergy D u) :=
  Poly.sum D (F := fun d _ _ u => (u d)^2) fun d _ => (Poly.obs d).pow 2

lemma reading_energy_nn (D : Finset ℕ) (u : ℕ → ℝ) : 0 ≤ readingEnergy D u :=
  sum_nonneg (fun _ _ => sq_nonneg _)

lemma reading_energy_budget (hL : 0 ≤ L) (D : Finset ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ Budget L C (fun _ _ u => readingEnergy D u) := by
  obtain ⟨C,hC,h⟩ := (reading_energy_poly D).normal_bound hL
  refine ⟨C,hC,reading_energy_poly D,?_⟩
  intro I J _ _ _ b T hb ht hs
  simpa only [standardTest,abs_of_nonneg (reading_energy_nn D _)] using! h b T hb ht hs

end Chaos

end Subthree.Frob.Residual.Retain
