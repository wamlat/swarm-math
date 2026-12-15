import Subthree.SamplingBranch

/-! Each draw has a law determined by the preceding vertices, with a uniform density bound and a finite conditional expectation identity. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

def Past {B : Type} (u : Fin k) (f : (Fin k → V) → B) :=
  ∀ v w, (∀ j, j < u → v j = w j) → f v = f w

omit [Fintype V] in
lemma Past.head {B : Type} {f : (Fin (k+1) → V) → B} (hf : Past 0 f)
    (v w : Fin (k+1) → V) : f v = f w :=
  hf v w fun _ hj => (Fin.not_lt_zero _ hj).elim

omit [Fintype V] in
lemma Past.tail {B : Type} {f : (Fin (k+1) → V) → B}
    (hf : Past u.succ f) (x : V) :
    Past u (fun w => f (Observe.cons x w)) := by
  intro v w h
  apply hf
  intro j
  cases j using Fin.cases
  · intro; rfl
  next i =>
    intro hi
    simpa only [Observe.cons,Fin.cons_succ] using h i (Fin.succ_lt_succ_iff.mp hi)

omit [Fintype V] in
lemma Past.lift {B : Type} {f : V → (Fin k → V) → B} (hf : ∀ x, Past u (f x)) :
    Past u.succ (fun v => f (v 0) (rest v)) := by
  intro v w h
  dsimp only
  rw [h 0 (Fin.succ_pos _)]
  exact hf _ _ _ fun j hj => h j.succ (Fin.succ_lt_succ_iff.mpr hj)

structure Step (π₀ : Weights (Fin k → V)) (ρ : Weights V) (D : ℝ)
    (u : Fin k) (τ : (Fin k → V) → Weights V) : Prop where
  past : Past u τ
  density : ∀ v, 0 < π₀.mass v → Ent.Density (τ v) ρ D
  replace : ∀ f : (Fin k → V) → V → ℝ, Past u f →
    π₀.mean (fun v => f v (v u)) = π₀.mean (fun v => (τ v).mean (f v))

def Process (π₀ : Weights (Fin k → V)) (ρ : Weights V) (D : ℝ) :=
  ∀ u, ∃ τ, Step π₀ ρ D u τ


end Sampling

end Subthree
