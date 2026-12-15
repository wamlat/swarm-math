import Subthree.ProcessMap

/-! Control the cost of a list through an affine upper bound on the new interaction at each step. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

open Ent Observe
variable {x y : W → Vec I} {f : W → ℝ} {n m : ℕ}

variable {σ : Weights (Fin n → W)} {R₀ : Matrix (Fin n → W) (Fin n → W) ℝ}
  {C : ℝ}

variable {u : (Fin n → W) → Vec I} {v : (Fin (n+1) → W) → Vec I}
  {h : (Fin n → W) → W → Vec I} {g : W → Vec I}

variable {F : Lists W I}

def Increment (μ : Weights W) (F : Lists W I) (g : W → Vec I) (n : ℕ) (c : ℝ) :=
  ∃ h, Step μ (F n) g (F (n+1)) h ∧
    (draws n μ).mean (fun t => energy μ (h t)) ≤ c

lemma Process.total (hf : Process μ F g)
    (hc : 0 ≤ c)
    (ha : ∀ j < n, Increment μ F g j (j*c+d)) :
    energy (draws n μ) (F n) ≤ n*(energy μ g + d) + n^2*c := by
  induction n with
  | zero => simp [energy,hf.start,Weights.mean_const]
  | succ n ih =>
    obtain ⟨h,hs,he⟩ := ha n (Nat.lt_succ_self _)
    rw [hs.energy_next,Nat.cast_succ]
    specialize ih fun j hj => ha j (Nat.lt_succ_of_lt hj)
    linarith only [ih,he,hc,mul_nonneg (Nat.cast_nonneg n) hc]

lemma Process.linear (hf : Process μ F g)
    (ha : ∀ j < n, Increment μ F g j d) :
    energy (draws n μ) (F n) ≤ n*(energy μ g + d) := by
  simpa using hf.total (n := n) (d := d) (le_refl 0)
    (fun j hj => by simpa using ha j hj)

lemma Process.quadratic (hf : Process μ F g)
    (hc : 0 ≤ c)
    (ha : ∀ j < n, Increment μ F g j (j*c)) :
    energy (draws n μ) (F n) ≤ n*energy μ g + n^2*c := by
  simpa using hf.total (n := n) (d := 0) hc
    (fun j hj => by simpa using ha j hj)

end Coupling

end Subthree.Frob
