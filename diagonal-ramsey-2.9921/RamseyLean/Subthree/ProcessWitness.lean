import Subthree.BudgetIncrease

/-! Separate the construction of the list and its differences from the choice of the test vector. -/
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

variable {N B : ℝ} {u₀ : (Fin n → W) → Vec J} {y₀ : (Fin n → W) → Vec I}
  {T : Coeff (Fin n → W) J I} {P : Finset ℕ}

variable {L₀ : ℝ} {F : Lists W I} {g : W → Vec I}

def Construction (μ : Weights W) (N B L₀ : ℝ) (n m : ℕ) (y : W → Vec I) :=
  ∃ (F : Lists W I) (g : W → Vec I),
    Process μ F g ∧ energy μ (fun i => y i-g i) ≤ B*N/L₀ ∧
    ∃ (J : Type) (_ : Fintype J) (u : (Fin n → W) → Vec J)
      (T : Coeff (Fin n → W) J I) (P : Finset ℕ), Budget μ N B L₀ m (F n) u T P

lemma Construction.witness (hy : Construction μ N B L₀ n m y)
    (hx : Source μ x N c C) (h : Schedule n N s L₀ m) :
    Witness μ N (max B (C*B)) L₀ n m x y := by
  obtain ⟨F,g,hf,he,J,_,u,T,P,hb⟩ := hy
  have ha := accuracy hx h he (hf.signal_eq x n)
  exact ⟨J,_,F n,u,T,P,hb.mono h.size.le h.level_pos.le (le_max_left _ _),
    ha.mono h.level_pos.le (le_max_right _ _)⟩

lemma Process.construct (hf : Process μ F g)
    (hg : energy μ (fun i => y i-g i) ≤ B*N/L₀)
    (hb : 0 ≤ B) (hd : (Fintype.card J:ℝ) ≤ B*N^2*L₀^6)
    {z : W → Vec J} (hz : Centered μ z) (hi : energy μ z ≤ B*N)
    (ho : energy (draws n μ) (F n) ≤ B*(n*N))
    (hp : ∀ j ∈ P, j ≤ m)
    (ht : ∑ i ∈ P, (draws n μ).mean (fun w => ‖T i w‖^2) ≤ B*(n*N)/L₀)
    (hc : Changes (F n) (sumVec z) T P) :
    Construction μ N B L₀ n m y := by
  refine ⟨F,g,hf,hg,J,_,sumVec z,T,P,hb,hd,?_,ho,hp,ht,hc⟩
  rw [list_energy,show meanVec μ z = 0 from hz,norm_zero]
  simpa only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero,
    mul_left_comm (n:ℝ)] using mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n)

end Coupling

end Subthree.Frob
