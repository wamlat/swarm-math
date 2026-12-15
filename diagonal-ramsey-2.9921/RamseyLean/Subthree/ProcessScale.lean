import Subthree.ProcessIncrement

/-! At most one inverse covariance scale of rows is needed. -/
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

variable {N B L₀ : ℝ}

lemma Schedule.shorter (hs : Schedule n N s L₀ m) {j : ℕ} (hj : j ≤ n) :
    j*(L₀/N) ≤ 1 := by
  rw [← mul_div_assoc,div_le_iff₀ hs.size,one_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hs.level_pos.le).trans hs.short

lemma Schedule.overhead (hs : Schedule n N s L₀ m) (hc : 0 ≤ c) :
    n^2*c ≤ c*(n*N)/L₀ := by
  apply (le_div_iff₀ hs.level_pos).mpr
  have hh := mul_le_mul_of_nonneg_left hs.short (mul_nonneg hc (Nat.cast_nonneg n))
  linarith only [hh]

lemma Process.cost (hf : Process μ F g) (hs : Schedule n N s L₀ m)
    (hc : 0 ≤ c)
    (ha : ∀ j < n, Increment μ F g j (j*c)) :
    energy (draws n μ) (F n) ≤ n*energy μ g + c*(n*N)/L₀ :=
  (hf.quadratic hc ha).trans (add_le_add le_rfl (hs.overhead hc))

lemma Process.small_cost (hf : Process μ F g) (hs : Schedule n N s L₀ m)
    (hg : energy μ g ≤ B*N/L₀) (hc : 0 ≤ c)
    (ha : ∀ j < n, Increment μ F g j (j*c)) :
    energy (draws n μ) (F n) ≤ (B+c)*(n*N)/L₀ :=
  ((hf.cost hs hc ha).trans
    (add_le_add (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n)) le_rfl)).trans_eq (by ring)

lemma Process.full_cost (hf : Process μ F g) (hs : Schedule n N s L₀ m)
    (hg : energy μ g ≤ B*N) (hc : 0 ≤ c)
    (ha : ∀ j < n, Increment μ F g j (j*c)) :
    energy (draws n μ) (F n) ≤ (B+c)*(n*N) := by
  have hn := hs.size
  have he := div_le_self (by positivity : 0 ≤ c*(n*N)) (by linarith [hs.minimum] : 1 ≤ L₀)
  exact ((hf.cost hs hc ha).trans
    (add_le_add (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n)) he)).trans_eq (by ring)

end Coupling

end Subthree.Frob
