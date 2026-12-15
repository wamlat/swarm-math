import Subthree.CenteredProducts

/-! Use one table for each list by summing the row tables before expanding. -/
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

def total (t : W → Table A I) (l : Fin n → W) : Table A I := ∑ a, t (l a)

def oneRow (t : W → Table A I) (S : Finset A) (w : W) := expand (t w) S

def rows (t : W → Table A I) (S : Finset A) : Coupling.Lists W (Key S I) :=
  fun _ l => expand (total t l) S

def interaction (t : W → Table A I) (S B : Finset A) (l : Fin n → W) (w : W) :=
  weave S B (oneRow t B w) (rows t (S \ B) n l)

omit [Fintype A] [DecidableEq A] [Nonempty I] in
lemma total_cons (t : W → Table A I) (w : W) (l : Fin n → W) :
    total t (Observe.cons w l) = t w + total t l := by
  rw [total,Fin.sum_univ_succ]
  simp only [Observe.cons,Fin.cons_zero,Fin.cons_succ,total]

lemma rows_start (hs : S.Nonempty) (t : W → Table A I) (l : Fin 0 → W) :
    rows t S 0 l = 0 := by
  simp only [rows,total,Finset.univ_eq_empty,Finset.sum_empty,expand_zero hs]

lemma rows_cons (hs : S.Nonempty) (t : W → Table A I) (l : Fin n → W) (w : W) :
    rows t S (n+1) (Observe.cons w l) = rows t S n l + oneRow t S w +
      ∑ B ∈ cuts S, interaction t S B l w := by
  rw [rows,total_cons,expand_next hs]
  rfl

end Slots

end Subthree.Frob
