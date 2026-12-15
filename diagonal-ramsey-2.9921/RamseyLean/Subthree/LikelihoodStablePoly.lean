import Subthree.LikelihoodStableAlgebra

/-! Every fixed polynomial in the measurements, with continuous coefficients in the trace parameters, is stable under spectral clipping. -/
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
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}
variable {l : Filter Sample} {Y : Matrix I I ℝ}

lemma Stable.word (h : ClampLimit l L) (ds : List ℕ) :
    Stable l (fun _ _ u => (ds.map u).prod) := by
  induction ds with
  | nil => simpa using Stable.fixed l 1
  | cons d ds ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (Stable.observation h d).mul h ih

lemma Stable.total {F : A → ScalarTest} (ha : ∀ i, Stable l (F i)) :
    Stable l (fun s τ u => ∑ i, F i s τ u) := by
  generalize (univ : Finset A) = D
  induction D using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Stable.fixed _ _
  | @insert a D hd ih =>
    simp only [sum_insert hd]
    exact (ha a).add ih

theorem Poly.stable (hf : Poly f) (h : ClampLimit l L) : Stable l f := by
  obtain ⟨A,_,ds,c,hc,he⟩ := hf
  rw [show f = fun s τ u => ∑ i, c i (parameters s τ) * ((ds i).map u).prod from
    funext fun s => funext fun τ => funext (he s τ)]
  exact Stable.total (F := fun i s τ u => c i (parameters s τ) * ((ds i).map u).prod)
    fun i => (Stable.coefficient h (hc i)).mul h (Stable.word h (ds i))

end Chaos

end Subthree.Frob.Residual.Retain
