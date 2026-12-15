import Subthree.SampleCompactness

/-! A level which sees both row partitions also reads the limit of a bounded table with varying coefficients. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted Tables
variable {p : ℕ → Level W} {n m : ℕ} {M : ℝ}

theorem table_read (P : Table W W M) (hp : P.left.join P.right ≤ p n) :
    ∃ g : Types p → ℝ, Measurable g ∧ ∀ x : Point (Pair W),
      Tendsto (fun i => P.val i (x.val i).1 (x.val i).2) U (𝓝 (g (project p x))) := by
  obtain ⟨t,ht⟩ := (show (p n).Finer (P.left.join P.right) from hp)
  let z (a : Labels p n) (i : ℕ) := P.output i (t a.1).1 (t a.2).2
  have hb (a : Labels p n) : Bounded (z a) := by
    refine ⟨M,Eventually.of_forall fun i => ?_⟩
    have he : z a i ∈ Set.Icc (0:ℝ) M := P.valid _ _ _
    rw [abs_of_nonneg he.1]
    exact he.2
  refine ⟨_,read_meas (fun a : Labels p n => limit (z a)),?_⟩
  intro x
  apply (hb (observe (p n) x)).converges.congr'
  filter_upwards [observe_spec (p n) x] with i hi
  unfold z
  rw [← hi]
  dsimp only
  rw [ht,ht]
  rfl

end Subthree.Frob.Loeb
