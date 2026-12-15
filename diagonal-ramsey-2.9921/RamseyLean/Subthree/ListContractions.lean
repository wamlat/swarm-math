import Subthree.SplitBound

/-! Compute the row and list costs of each partial contraction in the same space. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

open Tensor Coupling Overlaps Observe

variable {I J K W V : Type} {x y : A → I}

variable [Fintype A] [Nonempty I]

variable {t : W → Table A I} {n : ℕ}

variable [Fintype I] [Fintype W] {μ : Weights W}

variable [Fintype J] {Z : Matrix J (A → I) ℝ} {c d : ℝ}

def multiple (μ : Weights W) (t : W → Table A I) (Z : Matrix J (A → I) ℝ)
    (S : Finset A) (n : ℕ) :=
  energy (draws n μ) (fun l => slice Z S * rows t S n l)

def single (μ : Weights W) (t : W → Table A I) (Z : Matrix J (A → I) ℝ)
    (S : Finset A) :=
  energy μ (fun w => slice Z S * oneRow t S w)

def overhead (A : Type) [Fintype A] (c d : ℝ) :=
  (Fintype.card (Finset A):ℝ)^2*splitPrice A c d (Fintype.card A)

omit [DecidableEq A] in
lemma overhead_nonneg (A : Type) [Fintype A] (c d : ℝ) : 0 ≤ overhead A c d :=
  mul_nonneg (sq_nonneg _) (splitPrice_nonneg _ _ _ _)

lemma Prepared.increment (h : Prepared μ t Z b c d) (hs : S.Nonempty) (hn : n*b ≤ 1) :
    Increment μ (fun j l => slice Z S * rows t S j l)
      (fun w => slice Z S * oneRow t S w) n (n*overhead A c d) := by
  have hh := h.centered.increment hs (slice Z S) (fun _ hb => h.uniform_split hb hn)
  apply increment_mono hh
  rw [overhead,mul_left_comm (n:ℝ)]
  exact count_cuts _ (mul_nonneg (Nat.cast_nonneg n) (splitPrice_nonneg _ _ _ _))

theorem Prepared.list_upper (h : Prepared μ t Z b c d) (hs : S.Nonempty) (hn : n*b ≤ 1) :
    multiple μ t Z S n ≤ n * single μ t Z S + n^2*overhead A c d := by
  apply ((h.centered.process hs).map (slice Z S)).quadratic (overhead_nonneg _ _ _)
  intro j hj
  exact h.increment hs ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) h.fee).trans hn)

end Slots

end Subthree.Frob
