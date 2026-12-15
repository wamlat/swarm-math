import Subthree.MaskedRows

/-! Keep one distinguished coordinate for the exponential test. Another coordinate may carry a different vector family. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Grouping
open Slots Coupling
open scoped Classical
variable {A B C₀ D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C₀] [DecidableEq C₀] [Fintype D] [DecidableEq D]
  {f : W → ℝ} {F G : ℕ → ℝ} {H M d r₀ ε δ : ℝ}

def put (q : A) (x y : W → Vec I) (j : A) := if j = q then y else x

def joinedCost (F G : ℕ → ℝ) (p : ℕ) := max (F p) (G p)

variable {y : W → Vec I} {p q : A}

omit [Fintype A] in
lemma put_rows (hne : p ≠ q) (hn : 0 ≤ n) (hs : Source μ x n c C)
    (hx : Envelope μ x F) (hy : Envelope μ y G)
    (hu : energy μ x ≤ a*n) (hv : energy μ y ≤ b*n) :
    Trim.Rows μ (put q x y) p n (max a b) c C (joinedCost F G) := by
  refine ⟨by simpa only [put,ite_eq_right hne] using hs,?_,?_⟩
  · intro j
    unfold put
    split
    · exact hy.mono fun _ => le_max_right _ _
    exact hx.mono fun _ => le_max_left _ _
  intro j
  unfold put
  split
  · exact hv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)
  exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)

omit [Fintype I] [Fintype W] in
lemma put_word (q : A) (x : W → Vec I) (f : W → ℝ) (w : W) :
    word (fun j => put q x (fun i => f i • x i) j w) =
      f w • word (fun _ : A => x w) := by
  ext t
  simp only [word,Tensor.vec,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ q,Fintype.prod_eq_mul_prod_subtype_ne
    (fun j => x w (t j) ()) q]
  rw [put,ite_eq_left rfl,Matrix.smul_apply,smul_eq_mul,mul_assoc]
  congr 2
  exact prod_congr rfl fun j _ => by rw [put,ite_eq_right j.property]

end Grouping

end Residual

end Subthree.Frob
