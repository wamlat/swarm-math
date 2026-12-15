import Subthree.RunLikelihoodCut

/-! Finite measurement polynomials with continuous coefficients. The uncentered first matrix trace is excluded from the parameter list. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}

abbrev Parameters := Option ℕ → ℝ

def parameters (s : ℝ) (τ : ℕ → ℝ) : Parameters
  | none => s
  | some k => τ (k+1)

abbrev ScalarTest := ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ

def Poly (f : ScalarTest) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (ds : S → List ℕ) (c : S → Parameters → ℝ),
    (∀ i, Continuous (c i)) ∧
      ∀ s τ u, f s τ u = ∑ i, c i (parameters s τ) * ((ds i).map u).prod

lemma Poly.single (ds : List ℕ) {c : Parameters → ℝ} (hc : Continuous c) :
    Poly (fun s τ u => c (parameters s τ) * (ds.map u).prod) :=
  ⟨Unit,inferInstance,fun _ => ds,fun _ => c,fun _ => hc,fun _ _ _ => by rw [Fintype.sum_unique]⟩

lemma Poly.fixed (r : ℝ) : Poly (fun _ _ _ => r) := by
  simpa only [List.map_nil,List.prod_nil,mul_one] using
    Poly.single [] (c := fun _ => r) continuous_const

lemma Poly.param (k : Option ℕ) : Poly (fun s τ _ => parameters s τ k) := by
  simpa only [List.map_nil,List.prod_nil,mul_one] using
    Poly.single [] (c := fun z => z k) (continuous_apply k)

lemma Poly.obs (k : ℕ) : Poly (fun _ _ u => u k) := by
  simpa using Poly.single [k] (c := fun _ => 1) continuous_const

end Chaos

end Subthree.Frob.Residual.Retain
