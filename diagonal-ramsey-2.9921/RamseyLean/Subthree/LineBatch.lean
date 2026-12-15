import Subthree.LineRefresh

/-! A message consists of several independent batches. Any one cell can be resampled. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

def batches (d t : ℕ) (p : Weights A) := draws d (draws t p)

def pick (x : Fin d → Fin t → A) (q : Fin d → Fin t) (i : Fin d) := x i (q i)

def rewriteCell (x : Fin d → Fin t → A) (i : Fin d) (j : Fin t) (y : A) :=
  Function.update x i (Function.update (x i) j y)

lemma refresh_cell (p : Weights A) (i : Fin d) (j : Fin t)
    (g : (Fin d → Fin t → A) → ℝ) :
    (batches d t p).mean g = (batches d t p).mean
      (fun x => p.mean fun y => g (rewriteCell x i j y)) := by
  unfold batches
  rw [refresh (draws t p) i g,refresh (draws t p) i
    (fun x => p.mean fun y => g (rewriteCell x i j y))]
  congr 1
  funext x
  rw [refresh p j (fun v => g (Function.update x i v))]
  simp only [rewriteCell,Function.update_self,Function.update_idem]

omit [Fintype A] in
lemma pick_same (x : Fin d → Fin t → A) (q : Fin d → Fin t) (i : Fin d) (y : A) :
    pick (rewriteCell x i (q i) y) q = Function.update (pick x q) i y := by
  funext j
  by_cases hj : j = i <;> simp [pick,rewriteCell,hj]

omit [Fintype A] in
lemma pick_other (x : Fin d → Fin t → A) (q : Fin d → Fin t) (i : Fin d)
    {j : Fin t} (h : q i ≠ j) (y : A) :
    pick (rewriteCell x i j y) q = pick x q := by
  funext l
  by_cases hl : l = i <;> simp [pick,rewriteCell,hl,h]

end Subthree.Labels
