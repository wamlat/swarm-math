import Subthree.ClusterRead

/-! Each row tests one component of the pattern, and only one copy of a matching position can pass both tests. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

variable [DecidableEq A]

def copyTest (u : W → L → ℝ) (e : W → L → A) (b : A × A → A) (x : W) (t : L × A × A) :=
  if b t.2 = e x t.1 then u x t.1 else 0

omit [Fintype A] in
lemma copy_range (hf : Family μ u n k C) (e : W → L → A) (b : A × A → A) (x : W)
    (t : L × A × A) :
    0 ≤ copyTest u e b x t ∧ copyTest u e b x t ≤ u x t.1 := by
  unfold copyTest
  split <;> simp [hf.nonneg]

omit [Fintype W] [Fintype L] [Fintype A] in
lemma Bits.copy (hu : Bits u) (e : W → L → A) (b : A × A → A) : Bits (copyTest u e b) := by
  intro x t
  unfold copyTest
  split
  · exact hu x t.1
  exact Or.inl rfl

omit [Fintype W] in
lemma copy_matches (u v : W → L → ℝ) (e g : W → L → A) (w : W × W) (t : L × A × A) :
    t ∈ matchSet (copyTest u e Prod.fst) (copyTest v g Prod.snd) w ↔
      t.1 ∈ matchSet u v w ∧ t.2 = (e w.1 t.1,g w.2 t.1) := by
  rcases t with ⟨l,a,b⟩
  by_cases ha : a = e w.1 l <;> by_cases hb : b = g w.2 l <;>
    simp [mem_matchSet,score,copyTest,ha,hb]

end Subthree.Labels
