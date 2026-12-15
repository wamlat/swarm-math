import Subthree.DyadicSum

/-! A half-open dyadic cover including both boundary cases. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}


variable {H : ℝ} {F : Matrix I I ℝ} {G : Matrix J J ℝ}
namespace Middle
open Quad (kron kron_transpose)
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k m : ℕ}

variable {l j N : ℕ}

lemma cover (hl : l ≤ m) (hu : a ≤ 1/(2:ℝ)^l) (ha : 1/(2:ℝ)^m < a) :
    ∃ j ∈ Ico l m, a ∈ interval ((2:ℕ)^j) := by
  induction m, hl using Nat.le_induction with
  | base => exact (ha.not_ge hu).elim
  | succ m h ih =>
    rcases lt_or_ge (1/(2:ℝ)^m) a with ht|ht
    · obtain ⟨j,hj,he⟩ := ih ht
      exact ⟨j,mem_Ico.mpr ⟨(mem_Ico.mp hj).1,by have := (mem_Ico.mp hj).2; omega⟩,he⟩
    refine ⟨m,mem_Ico.mpr ⟨h,Nat.lt_succ_self _⟩,?_⟩
    rw [interval,Set.mem_Ioc]
    push_cast
    rw [pow_succ'] at ha
    exact ⟨ha,ht⟩

def band (n : ℝ) (l : ℕ) := Set.Ioc ((2:ℝ)^l/n) (1/(2:ℝ)^l)

lemma cover_band (hl : 2*l ≤ N) (hn : (2:ℝ)^N ≤ n) (hu : n < (2:ℝ)^(N+1))
    (ha : a ∈ band n l) :
    ∃ j ∈ Ico l (N+1-l), a ∈ interval ((2:ℕ)^j) := by
  apply cover (by omega) ha.2
  refine lt_trans ?_ ha.1
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  rw [div_lt_div_iff₀ (by positivity) hn',one_mul,← pow_add,Nat.add_sub_of_le (by omega)]
  exact hu

lemma bit_nonneg (s : Set ℝ) (x : ℝ) : 0 ≤ selectBit s x := by
  unfold selectBit
  split <;> norm_num

lemma cover_bit (hl : 2*l ≤ N) (hn : (2:ℝ)^N ≤ n) (hu : n < (2:ℝ)^(N+1)) (a : ℝ) :
    selectBit (band n l) a ≤
      ∑ j ∈ Ico l (N+1-l), selectBit (interval ((2:ℕ)^j)) a := by
  classical
  by_cases h : a ∈ band n l
  · obtain ⟨j,hj,he⟩ := cover_band hl hn hu h
    apply le_trans _ (single_le_sum (f := fun j => selectBit (interval ((2:ℕ)^j)) a)
      (fun i _ => bit_nonneg _ _) hj)
    simp only [selectBit,ite_eq_left h,ite_eq_left he,le_refl]
  rw [show selectBit (band n l) a = 0 by simp only [selectBit,ite_eq_right h]]
  exact sum_nonneg fun _ _ => bit_nonneg _ _


end Middle

end Localize

end Residual

end Subthree.Frob
