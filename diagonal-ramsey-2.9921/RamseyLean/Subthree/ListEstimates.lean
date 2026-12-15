import Subthree.FractionalTail

/-! Uniform count estimates for a pair of lists on any two finite
probability spaces, including lists of conditional means. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Weighted Finset

namespace Labels
variable {W V I : Type} [Fintype W] [Fintype V] [DecidableEq I]
  {μ : Weights W} {ν : Weights V} {n k : ℕ} {C : ℝ}
  {f : W → I → ℝ} {g : V → I → ℝ}

def smallSums (μ : Weights W) (f : W → I → ℝ) (n : ℕ) (C : ℝ) : Prop :=
  ∀ S : Finset I, S.card ≤ n → ∀ p : ℕ, 0 < p →
    μ.mean (fun i => (partialSum f S i)^p) ≤ (C*p)^p

omit [DecidableEq I] [Fintype W] in
lemma ps_nn (hf : ∀ i l, 0 ≤ f i l) (S : Finset I) (i : W) :
    0 ≤ partialSum f S i := sum_nonneg fun l _ => hf i l

theorem smallSums.long (h : smallSums μ f n C) (hf : ∀ i l, 0 ≤ f i l)
    (hk : 0 < k) {S : Finset I} (hs : S.card ≤ k*n) {p : ℕ} (hp : 0 < p) :
    μ.mean (fun i => (partialSum f S i)^p) ≤ (k:ℝ) * (k*C*p)^p := by
  obtain ⟨T,ht,he⟩ := blocks hs
  have he' (i : W) : partialSum f S i = ∑ j, partialSum f (T j) i := he (f i)
  simp_rw [he']
  apply (μ.mean_mono (fun i => sum_power hk (fun j => ps_nn hf (T j) i) p)).trans
  rw [Weights.mean_scale,mean_sum,mul_assoc (k:ℝ) C,mul_pow (k:ℝ),
    mul_left_comm (k:ℝ) ((k:ℝ)^p)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
    univ.sum_le_card_nsmul (fun j => μ.mean fun i => (partialSum f (T j) (i:W))^p)
      ((C*p)^p) (fun j _ => h _ (ht j) p hp)

variable [Fintype I]

structure Family (μ : Weights W) (f : W → I → ℝ) (n k : ℕ) (C : ℝ) : Prop where
  power : 0 < n
  width : 0 < k
  constant : 0 < C
  size : Fintype.card I ≤ k*n^2
  nonneg : ∀ i l, 0 ≤ f i l
  one : ∀ i l, f i l ≤ 1
  rare : ∀ l, μ.mean (fun i => f i l) ≤ C/n
  length : ∀ i, ∑ l, f i l ≤ ↑(k*n)
  tails : smallSums μ f n C

def matchesAt (f : W → I → ℝ) (g : V → I → ℝ) (i : W) (v : V) :=
  ∑ l, f i l * g v l

omit [DecidableEq I] [Fintype W] [Fintype V] in
lemma match_symm (f : W → I → ℝ) (g : V → I → ℝ) (i : W) (v : V) :
    matchesAt f g i v = matchesAt g f v i := by simp only [matchesAt,mul_comm (f i _)]

omit [DecidableEq I] in
lemma Family.matches_nn {m : ℕ} {D : ℝ} (hf : Family μ f n k C) (hg : Family ν g n m D)
    (i : W) (v : V) : 0 ≤ matchesAt f g i v :=
  sum_nonneg fun _ _ => mul_nonneg (hf.nonneg _ _) (hg.nonneg _ _)

omit [DecidableEq I] [Fintype I] in
lemma speed_pos (hc : 0 < C) : 0 < speed C := by
  have : 0 < log 2 := log_pos (by norm_num)
  unfold speed
  positivity

theorem Family.match_exp {m : ℕ} {D : ℝ} (hf : Family μ f n k C) (hg : Family ν g n m D)
    (i : W) : ν.mean (fun v => exp (speed (k*D)*matchesAt f g i v)) ≤ 1+4*(k:ℝ) := by
  have hk := hf.width
  have hd := hg.constant
  have hkd : 0 < k*D := by positivity
  apply fractional hg.nonneg (f i) (hf.nonneg i) (hf.one i)
    (Nat.mul_pos hk hf.power) (hf.length i) (speed_pos hkd)
  intro T ht
  exact exp_power (ps_nn hg.nonneg T) (by exact_mod_cast hk)
    hkd (fun _ hp => hg.tails.long hg.nonneg hk ht hp)

theorem Family.match_moment {m : ℕ} {D : ℝ} (hf : Family μ f n k C) (hg : Family ν g n m D)
    (i : W) (p : ℕ) : ν.mean (fun v => (matchesAt f g i v)^p) ≤
      momentBound (speed (k*D)) (1+4*(k:ℝ)) p := by
  have hk := hf.width
  have hd := hg.constant
  have h := moment_of_exp (μ := ν) (f := matchesAt f g i)
    (A := 1+4*(k:ℝ)) (speed_pos (by positivity : 0 < k*D)) (by
      simp_rw [fun v => abs_of_nonneg (hf.matches_nn hg i v)]
      exact hf.match_exp hg i) p
  simpa only [fun v => abs_of_nonneg (hf.matches_nn hg i v)] using h

def indicator (F : W → Finset I) (i : W) (l : I) : ℝ := if l ∈ F i then 1 else 0

omit [Fintype I] in
lemma Short.indicators {F : W → Finset I} (h : Short μ F n C) :
    smallSums μ (indicator F) n C := h

omit [Fintype W] [Fintype V] in
lemma intersection (F : W → Finset I) (G : V → Finset I) (i : W) (v : V) :
    matchesAt (indicator F) (indicator G) i v = count (F i) (G v) := by
  simp [matchesAt,indicator,count,inter_comm]

end Labels
end Subthree
