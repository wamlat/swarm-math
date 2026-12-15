import Subthree.ReviseTable

/-! Update all moment bounds simultaneously, including the constant term on the empty set. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

open Tensor Coupling Overlaps Observe Residual

variable {A W I J K : Type} [Fintype A] [DecidableEq A] [Fintype W] [Fintype I]
  [Nonempty I] [Fintype J] [Fintype K] {μ : Weights W} {t u v : W → Table A I}
  {Z : Matrix J (A → I) ℝ} {B C D S : Finset A} {R T : Finset (Finset A)}
  {a b c d H N L₀ : ℝ} {G F : ℕ → ℝ} {r : ℕ}

def nextEnvelope (G : ℕ → ℝ) (p : ℕ) :=
  max (G p) (sumEnvelope G (productEnvelope (correctionEnvelope G) G) p)

lemma revise_envelope (hb : B.Nonempty) (ht : ∀ S, Envelope μ (oneRow t S) G)
    {z : W → Vec (Key B I)} (hz : Envelope μ z (correctionEnvelope G)) (S : Finset A) :
    Envelope μ (oneRow (revise t B z) S) (nextEnvelope G) := by
  by_cases hs : B ⊆ S
  · rw [revise_above hb hs]
    exact ((ht S).add (hz.box (ht _) _)).mono fun _ => le_max_right _ _
  · rw [revise_skip hs]
    exact (ht S).mono fun _ => le_max_left _ _

def displacement (μ : Weights W) (t u : W → Table A I) (Z : Matrix J (A → I) ℝ)
    (S : Finset A) :=
  energy μ (fun i => slice Z S * (oneRow u S i - oneRow t S i))

lemma displacement_self (μ : Weights W) (t : W → Table A I)
    (Z : Matrix J (A → I) ℝ) (S : Finset A) :
    displacement μ t t Z S = 0 := by
  simp [displacement,energy,Weights.mean_const]

end Slots

end Subthree.Frob
