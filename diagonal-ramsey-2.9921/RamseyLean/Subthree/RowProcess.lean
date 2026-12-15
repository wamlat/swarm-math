import Subthree.StepPairing

/-! All list lengths share the same one-row projection. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

open Ent Observe
variable {x y : W → Vec I} {f : W → ℝ} {n m : ℕ}

variable {σ : Weights (Fin n → W)} {R₀ : Matrix (Fin n → W) (Fin n → W) ℝ}
  {C : ℝ}

abbrev Lists (W I : Type) := ∀ n : ℕ, (Fin n → W) → Vec I

structure Process (μ : Weights W) (F : Lists W I) (g : W → Vec I) : Prop where
  start : ∀ t, F 0 t = 0
  step : ∀ n, ∃ h, Step μ (F n) g (F (n+1)) h

namespace Process
variable {F : Lists W I} {g : W → Vec I} (hf : Process μ F g)
include hf

lemma centered (n : ℕ) : Centered (draws n μ) (F n) := by
  induction n with
  | zero => simp [Centered,meanVec,hf.start]
  | succ n ih =>
    obtain ⟨_,hs⟩ := hf.step n
    exact hs.centered ih

omit [Fintype I] in
lemma single : Centered μ g := by
  obtain ⟨_,hs⟩ := hf.step 0
  exact hs.single

lemma signal_eq (x : W → Vec I) (n : ℕ) :
    signal μ x (F n) = n*rowSignal μ x g := by
  induction n with
  | zero => simp [signal,hf.start,Weights.mean_const]
  | succ n ih =>
    obtain ⟨_,hs⟩ := hf.step n
    rw [hs.signal_next (hf.centered n) x,ih,Nat.cast_succ,add_mul,one_mul]

end Process

end Coupling

end Subthree.Frob
