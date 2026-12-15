import Subthree.WickJoin

/-! The same finite row partitions predict Gaussian moment tensors for both graph remainders at every positive order. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}

variable {E F Z : Projector R.Row}

open Residual Residual.Flat
open scoped Classical
namespace ThreePieces
variable (h : R.ThreePieces E F Z)
include h


open Cells Cells.Level Wick

theorem gaussian_partitions (P₀ : Level R.Row) :
    ∃ p : ℕ → Level R.Row, (∀ l, (p l).Finer P₀) ∧
      ∀ j, Gaussian (h.regime j).moments p := by
  obtain ⟨q,u,hq,eq,_⟩ := P₀.refinements (R.cell_uniform true Z)
  obtain ⟨r,v,_,er,_⟩ := P₀.refinements (R.cell_uniform false Z)
  let p := fun l => (q l).join (r l)
  have hn {k l : ℕ} (hkl : k ≤ l) : (p l).Finer (p k) :=
    finer_join (eq.nested hkl) (er.nested hkl)
  refine ⟨p,fun l => (Level.left _ _).trans (hq l),?_⟩
  intro j
  apply of_energy (h := (h.regime j).moments) (h.regime j).diffuse
    (b := if j then u else v) _ (R.cell_uniform j Z) (h.pairings j)
  cases j
  · exact refine_energy er hn (fun _ => Level.right _ _)
  exact refine_energy eq hn (fun _ => Level.left _ _)


end ThreePieces

end Subthree.Run
