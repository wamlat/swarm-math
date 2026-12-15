import Subthree.PrefixSelectLeaders

/-! Invariance of the three readings when the tuple of positions is transported through a bijection. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra MeasureTheory
open scoped Topology ENNReal Classical
variable {j c : Bool} {F x y : ℝ}
open Frob.Prefix
variable {k n : ℕ} {t : ℝ} {a : Fin k → ℕ} {T : Finset (Fin k → ℕ)}
variable {I H E : Type} {S : Finset I} {T : Finset H}

lemma Reading.reindex (z : Reading) (j c : Bool) (t F x : ℝ)
    {p : I → E} {p' : H → E} (B : Set (Fin k → E))
    {e : I → H} (he : Set.BijOn e S T) (hp : ∀ u ∈ S, p u = p' (e u))
    {f : Bool → I → ℝ} {g : Bool → H → ℝ} (hf : ∀ b u, u ∈ S → f b u = g b (e u)) :
    z.total j t F c x f (markedChoices S p B) = z.total j t F c x g (markedChoices T p' B) := by
  apply marked_reindex B he hp
  intro a ha
  apply congrArg (z.eval j F c)
  unfold choiceScore
  apply congrArg (x - ·)
  apply sum_congr rfl
  intro l _
  rw [hf _ _ (ha l),hf _ _ (ha l)]
  rfl

end Subthree.Run
