import Subthree.LikelihoodMultiplierContinuous

/-! Substitute bounded coordinate tests into a measurement polynomial while keeping the parameters unchanged. -/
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

lemma Multiplier.coeff {c : Parameters → ℝ} (hc : Continuous c) (L : ℝ) :
    Multiplier L (fun s τ _ => c (parameters s τ)) := by
  obtain ⟨M,hM⟩ := (compact_box L).exists_bound_of_continuousOn hc.continuousOn
  have hp : Poly (fun s τ _ => c (parameters s τ)) := by
    simpa only [List.map_nil,List.prod_nil,mul_one] using Poly.single [] hc
  apply hp.multiplier (le_max_right M 0)
  intro s τ u hs
  rw [← Real.norm_eq_abs]
  exact (hM _ hs).trans (le_max_left _ _)

lemma Multiplier.word {v : ℕ → ℝ → ℝ}
    (hv : ∀ i, Multiplier L (fun _ _ u => v i (u i))) (ds : List ℕ) :
    Multiplier L (fun _ _ u => (ds.map (fun i => v i (u i))).prod) := by
  induction ds with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    exact Multiplier.fixed 1 L
  | cons i ds ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (hv i).mul ih

theorem Poly.substitute (hf : Poly f) {v : ℕ → ℝ → ℝ}
    (hv : ∀ i, Multiplier L (fun _ _ u => v i (u i))) :
    Multiplier L (fun s τ u => f s τ (fun i => v i (u i))) := by
  obtain ⟨A,_,ds,c,hc,he⟩ := hf
  simp only [he]
  exact Multiplier.total (F := fun i s τ u =>
    c i (parameters s τ) * ((ds i).map (fun k => v k (u k))).prod)
    fun i => (Multiplier.coeff (hc i) L).mul (Multiplier.word hv (ds i))

end Chaos

end Subthree.Frob.Residual.Retain
