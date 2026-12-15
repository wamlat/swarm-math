import Subthree.PredictBound

/-! Varying row laws and label sets. The initial observation may
be prescribed, subject to a subpolynomial size bound. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Overlaps Labels Observe Ultra
open Mixed (residual)

variable {W V L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  [∀ i, Fintype (L i)] {n : ℕ → ℕ}

structure Lists (W L : ℕ → Type) [∀ i, Fintype (W i)] [∀ i, Fintype (L i)] (n : ℕ → ℕ) where
  μ : ∀ i, Weights (W i)
  f : ∀ i, W i → L i → ℝ
  k : ℕ
  C : ℝ
  valid : ∀ᶠ i in U, Family (μ i) (f i) (n i) k C

namespace Lists
variable (R : Lists W L n)

def matrix (i : ℕ) : Mats W L i := rows (R.μ i) (R.f i)

lemma constant : 0 < R.C := R.valid.exists.choose_spec.constant

lemma controlled [∀ i, DecidableEq (L i)] : Controlled (gram R.matrix) :=
  Controlled.of_bound (C := √(massBound R.k R.C))
    (R.valid.mono fun _ hi => gram_bound hi)

structure Observation (R : Lists W L n) [∀ i, DecidableEq (W i)] where
  r : ∀ i, W i → W i
  z : ∀ i, W i → W i
  b : ℕ → ℝ
  slow : Rates.Slow b
  size_le : ∀ᶠ i in U, size (r i) ≤ b (n i)
  accurate : ∀ᶠ i in U, Accurate (R.μ i) (R.f i) (n i) R.k R.C (Rates.penalty (n i)) (r i) (z i)

variable [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (L i)]

theorem observe (r : ∀ i, W i → W i) {b : ℕ → ℝ}
    (hb : Rates.Slow b) (hs : ∀ᶠ i in U, size (r i) ≤ b (n i)) :
    ∃ Z : Observation R, Z.r = r ∧ Z.b = b := by
  have h : ∀ᶠ i in U, ∃ z, Accurate (R.μ i) (R.f i) (n i) R.k R.C
      (Rates.penalty (n i)) (r i) z :=
    R.valid.mono fun i hi => observation hi (Rates.penalty_pos _) _
  let _ : ∀ i, Nonempty (W i → W i) := fun _ => ⟨id⟩
  obtain ⟨z,hz⟩ := witnesses h
  exact ⟨⟨r,z,b,hb,hs,hz⟩,rfl,rfl⟩

namespace Observation
variable {R : Lists W L n} (Z : Observation R)

def prediction (i : ℕ) : Mats W L i :=
  rows (R.μ i) (estimates (R.μ i) (Z.z i) (R.f i))

def remainder (i : ℕ) : Mats W L i :=
  rows (R.μ i) (residual (R.μ i) (Z.z i) (R.f i))

omit [∀ i, DecidableEq (L i)] in
lemma partition_size :
    ∃ a : ℕ → ℝ, Rates.Slow a ∧ ∀ᶠ i in U, size (Z.z i) ≤ a (n i) := by
  refine ⟨_,Rates.size_limit R.k Z.slow,?_⟩
  filter_upwards [Z.size_le,Z.accurate] with i hi ha
  exact ha.small.trans (add_le_add_left hi _)

lemma controlled_prediction : Controlled (gram Z.prediction) :=
  Controlled.of_bound (C := √(massBound R.k R.C))
    (Z.accurate.mono fun _ hi => gram_bound hi.fractional)

lemma controlled_remainder : Controlled (gram Z.remainder) :=
  Controlled.of_bound (C := 2*√(massBound R.k R.C))
    (R.valid.mono fun i hi => residual_bound hi (Z.z i))

end Observation
end Lists
end Subthree.Frob
