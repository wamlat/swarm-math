import Subthree.RunChoiceReindex

/-! A fixed selection of tuples only needs convergence at ordinals within the recorded range. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra MeasureTheory
open scoped Topology ENNReal Classical
variable {j c : Bool} {F x y : ℝ}
open Frob.Prefix
variable {k n : ℕ} {t : ℝ} {a : Fin k → ℕ} {T : Finset (Fin k → ℕ)}

lemma Reading.total_limit (z : Reading) (j c : Bool) (t F : ℝ)
    {u : ℕ → ℝ} {v : ℕ → Bool → ℕ → ℝ} {f : Bool → ℕ → ℝ}
    (hu : Tendsto u U (𝓝 x)) (hv : ∀ b l, l < n → Tendsto (fun i => v i b l) U (𝓝 (f b l)))
    (hs : T ⊆ choices (range n) k) :
    Tendsto (fun i => z.total j t F c (u i) (v i) T) U (𝓝 (z.total j t F c x f T)) := by
  apply tendsto_finsetSum
  intro a ha
  apply ((z.cont j c F).tendsto _).comp
    (f := fun i => choiceScore j t (u i) (v i) a)
  apply hu.sub
  apply tendsto_finsetSum
  intro l _
  have he := mem_range.mp ((mem_choices.mp (hs ha)).1 l)
  exact (hv j _ he).add ((hv (!j) _ he).const_mul t)

end Subthree.Run
