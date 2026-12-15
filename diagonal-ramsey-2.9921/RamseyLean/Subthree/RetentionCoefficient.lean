import Subthree.RetentionHigher

/-! The two blocks of a coefficient tensor. Its squared pair norm is controlled by even moments of the two scaled kernels. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}

abbrev Shape (I J : Type) (p q : ℕ) := (Fin p → I) × (Fin q → J)

def coefficient (p q : ℕ) (z : Vec I) (T : Vec J) : Vec (Shape I J p q) :=
  box (Equiv.refl _) (word (fun _ : Fin p => z)) (word (fun _ : Fin q => T))

lemma coefficient_inner (p q : ℕ) (x z : Vec I) (S T : Vec J) :
    ⟪coefficient p q x S,coefficient p q z T⟫ = ⟪x,z⟫^p * ⟪S,T⟫^q := by
  simp only [coefficient,box_inner,word_inner,prod_const,card_univ,Fintype.card_fin]

def pairMoment (ν : Weights V) (n : ℝ) (x : V → Vec I) (p : ℕ) :=
  ν.mean fun v => ν.mean fun w => (n*⟪x v,x w⟫)^(4*p)

lemma coefficient_sq (p q : ℕ) (ν : Weights V) (n : ℝ) (x : V → Vec I) (y : V → Vec J) :
    2*(n^(p+q)*pairingNorm ν (fun v => coefficient p q (x v) (y v)))^2 ≤
      pairMoment ν n x p + pairMoment ν n y q := by
  rw [mul_pow,pairing_sq,pairMoment,pairMoment,← Weights.mean_add,← Weights.mean_scale,
    ← Weights.mean_scale]
  apply ν.mean_mono
  intro v
  rw [← Weights.mean_add,← Weights.mean_scale,← Weights.mean_scale]
  apply ν.mean_mono
  intro w
  rw [coefficient_inner,pow_add,mul_comm 4 p,mul_comm 4 q,pow_mul,pow_mul,mul_pow n _ p,mul_pow n _ q]
  linarith only [sq_nonneg ((n^p * ⟪x v,x w⟫^p)^2 - (n^q * ⟪y v,y w⟫^q)^2)]

lemma coefficient_bound {p q : ℕ} {x : V → Vec I} {y : V → Vec J}
    (hn : 0 < n) (hc : 0 ≤ C)
    (hx : pairMoment ν n x p ≤ C^2) (hy : pairMoment ν n y q ≤ C^2) :
    pairingNorm ν (fun v => coefficient p q (x v) (y v)) ≤ C/n^(p+q) := by
  rw [le_div_iff₀ (pow_pos hn _),mul_comm]
  apply le_of_sq_le_sq _ hc
  linarith only [coefficient_sq p q ν n x y,hx,hy]

end Subthree.Frob.Residual.Retain
