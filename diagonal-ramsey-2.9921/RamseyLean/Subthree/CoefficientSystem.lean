import Subthree.SpectralEstimate

/-! Algebra of coefficient matrices. Adjoin the identity if the
original algebra acts only on initial supports. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (J i)]

structure Coeff (J : ℕ → Type) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] where
  carrier : Set (∀ i, Mats J J i)
  bounded : ∀ X ∈ carrier, ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ i in U, Op (X i) c
  unit : (fun _ => 1) ∈ carrier
  plus : ∀ {X Y}, X ∈ carrier → Y ∈ carrier → (fun i => X i + Y i) ∈ carrier
  times : ∀ {X Y}, X ∈ carrier → Y ∈ carrier → (fun i => X i * Y i) ∈ carrier
  scale : ∀ (r : ℝ) {X}, X ∈ carrier → (fun i => r • X i) ∈ carrier
  adj : ∀ {X}, X ∈ carrier → (fun i => (X i)ᵀ) ∈ carrier

namespace Coeff
variable (F : Coeff J)

lemma power {X : ∀ i, Mats J J i} (h : X ∈ F.carrier) (k : ℕ) :
    (fun i => (X i)^k) ∈ F.carrier := by
  induction k with
  | zero => simpa only [pow_zero] using F.unit
  | succ k ih => simpa only [pow_succ] using F.times ih h

variable {q : ∀ i, Axes (J i)} {d : ∀ i, J i → ℝ}

lemma polynomial (h : (fun i => (q i).mat (d i)) ∈ F.carrier) (p : Polynomial ℝ) :
    (fun i => (q i).mat (fun j => p.eval (d i j))) ∈ F.carrier := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simpa only [Polynomial.eval_add,Axes.add] using F.plus hp hr
  | monomial k a =>
    simpa only [Polynomial.eval_monomial,Axes.smul,Axes.poly_power] using
      F.scale a (F.power h k)

theorem continuous (h : (fun i => (q i).mat (d i)) ∈ F.carrier)
    {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ X ∈ F.carrier, ∀ᶠ i in U, Op (X i - (q i).mat (fun j => f (d i j))) ε := by
  obtain ⟨c,hc,hb⟩ := F.bounded _ h
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-c) c f hf.continuousOn _ he
  refine ⟨_,F.polynomial h p,?_⟩
  filter_upwards [hb] with i hi
  exact (q i).poly_error hc he.le hi hp

def Approximates (n : ℕ → ℕ) (A : ∀ i, Mats J J i) :=
  ∀ ε : ℝ, 0 < ε → ∃ B ∈ F.carrier,
    ∀ᶠ i in U, nuclear (A i-B i) ≤ ε*(n i:ℝ)^2

end Coeff
end Subthree.Frob
