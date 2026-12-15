import Subthree.WickPartialSum

/-! Transport an involution and the entire Wick polynomial along a bijection of slots. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Wick
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B D K I J S T : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype K]
  [Fintype I] [Fintype J] [Fintype S] [Fintype T] [DecidableEq A] [DecidableEq B]
  [DecidableEq D] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {c d : A → A → ℝ}
variable {x : A → ℝ} {y : B → ℝ} {v : B → B → ℝ}

def rename (e : A ≃ B) (f : PartialMatching A) : PartialMatching B :=
  ⟨fun i => e (f.val (e.symm i)),fun i => by simp only [Equiv.symm_apply_apply,
    f.property _,Equiv.apply_symm_apply]⟩

def renameEquiv (e : A ≃ B) : PartialMatching A ≃ PartialMatching B where
  toFun := rename e
  invFun := rename e.symm
  left_inv f := Subtype.ext (funext fun i => by simp [rename])
  right_inv f := Subtype.ext (funext fun i => by simp [rename])

theorem shifted_congr (e : A ≃ B) (hv : ∀ i j, v i j = v j i)
    (hx : ∀ i, x i = y (e i)) (hc : ∀ i j, c i j = v (e i) (e j)) :
    shifted x c = shifted y v := by
  have hs (i j) : c i j = c j i := by rw [hc,hc,hv]
  rw [shifted_sum hs,shifted_sum hv,← (renameEquiv e).sum_comp]
  apply sum_congr rfl
  intro f _
  exact partial_congr e hv hx hc fun i => by simp [renameEquiv,rename]

end Chaos

end Subthree.Frob.Residual.Retain
