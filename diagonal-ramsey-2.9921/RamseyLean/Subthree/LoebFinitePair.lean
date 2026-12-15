import Subthree.LoebPairLimit

/-! Finite sums of squares from a common Gaussian family orthogonal to two distinguished coordinates. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
open Compare
variable {Z : Bool → Ω → ℝ} {Q : Ω → Plane}

def squares {J : Type} (H : J → Ω → ℝ) {A : Type} [Fintype A] (s : A → J) (ω : Ω) :=
  ∑ i, H (s i) ω ^ 2

def coords (Z : Bool → Ω → ℝ) (ω : Ω) : Plane := (Z true ω,Z false ω)

structure SquarePair (ν : Measure Ω) (Z : Bool → Ω → ℝ) where
  J : Type
  H : J → Ω → ℝ
  family : Family ν H
  u : Bool → J
  read : ∀ j, H (u j) = Z j
  A : Type
  B : Type
  [fa : Fintype A]
  [fb : Fintype B]
  s : A → J
  t : B → J
  left : ∀ j i, (∫ ω, Z j ω * H (s i) ω ∂ν) = 0
  right : ∀ j k, (∫ ω, Z j ω * H (t k) ω ∂ν) = 0
  a : ℝ
  b : ℝ

attribute [instance] SquarePair.fa SquarePair.fb

variable (D : SquarePair ν Z)

def SquarePair.pair (ω : Ω) : Plane :=
  (squares D.H D.s ω - D.a,squares D.H D.t ω - D.b)

def SquarePair.decode (x : D.A ⊕ D.B → ℝ) : Plane :=
  ((∑ i, x (.inl i) ^ 2) - D.a,(∑ k, x (.inr k) ^ 2) - D.b)

lemma SquarePair.decode_meas : Measurable D.decode := by
  unfold decode
  fun_prop

lemma SquarePair.pair_meas : Measurable D.pair :=
  D.decode_meas.comp (block_meas D.family.meas (Sum.elim D.s D.t))

end Subthree.Frob.Loeb
