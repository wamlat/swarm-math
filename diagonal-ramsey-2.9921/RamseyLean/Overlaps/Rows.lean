module

public import Overlaps.Calibration

/-! Restricting a distribution to the common good rows. -/

@[expose] public section
noncomputable section
namespace Overlaps
open Finset Real

namespace Weights
variable {V : Type} [Fintype V] (μ : Weights V)

def lost (G : V → Prop) [DecidablePred G] := μ.mean (fun i => if G i then 0 else 1)

lemma lost_union (G J : V → Prop) [DecidablePred G] [DecidablePred J] :
    μ.lost (fun i => G i ∧ J i) ≤ μ.lost G + μ.lost J := by
  unfold lost
  rw [← mean_add]
  apply mean_mono
  intro i
  by_cases h : G i <;> by_cases h' : J i <;> simp [h,h']

lemma positive_lost : μ.lost (fun i => 0 < μ.mass i) = 0 := by
  unfold lost mean
  apply sum_eq_zero
  intro i _
  dsimp only
  split
  · exact mul_zero _
  · rename_i h
    rw [le_antisymm (not_lt.mp h) (μ.nonneg i), zero_mul]

lemma lost_variance (r : V → ℝ) {t : ℝ} (ht : 0 < t) :
    μ.lost (fun i => |r i-1| ≤ t) ≤ μ.mean (fun i => (r i-1)^2)/t^2 := by
  rw [le_div_iff₀' (by positivity : 0 < t^2), lost, ← mean_scale]
  apply mean_mono
  intro i
  split
  · rw [mul_zero]; exact sq_nonneg _
  · rename_i h
    rw [mul_one, ← sq_abs (r i - 1)]
    exact pow_le_pow_left₀ ht.le (lt_of_not_ge h).le _

variable (G : V → Prop) [DecidablePred G]

def kept := 1 - μ.lost G

lemma mass_kept : (∑ i : Subtype G, μ.mass i.val) = μ.kept G := by
  rw [← Finset.sum_subtype (univ.filter G) (by simp : ∀ i, i ∈ univ.filter G ↔ G i) μ.mass,
    sum_filter, kept, lost, mean, ← μ.total, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : G i <;> simp [hi,μ.total]

def restrict (h : 0 < μ.kept G) : Weights (Subtype G) where
  mass i := μ.mass i.val / μ.kept G
  nonneg i := div_nonneg (μ.nonneg _) h.le
  total := by rw [← sum_div, mass_kept, div_self h.ne']

lemma restrict_mean (h : 0 < μ.kept G) (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) :
    μ.kept G * (μ.restrict G h).mean (fun i => f i.val) ≤ μ.mean f := by
  have e : μ.kept G * (μ.restrict G h).mean (fun i => f i.val) =
      ∑ i : Subtype G, μ.mass i.val * f i.val := by
    rw [mean, mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [restrict,← mul_assoc, mul_div_cancel₀ _ h.ne']
  rw [e, ← Finset.sum_subtype (univ.filter G) (by simp : ∀ i, i ∈ univ.filter G ↔ G i)
    (fun i => μ.mass i * f i), mean]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
    mul_nonneg (μ.nonneg i) (hf i)

lemma mean_except {X Y : V → ℝ} (h : ∀ i, 0 < μ.mass i → X i ≤ Y i) :
    μ.mean X ≤ μ.mean Y := by
  apply sum_le_sum
  intro i _
  rcases (μ.nonneg i).eq_or_lt with h0|h0
  · rw [← h0,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (h i h0) h0.le

end Weights

namespace Cert

/-- One side of the weighted maximum. The inactive side uses the
constant indicator 1 and therefore has zero covariance. -/
structure Arm (V : Type) [Fintype V] (p r : ℝ) where
  ν : Weights V
  H : V → V → ℝ
  β : ℝ
  bp : 0 < β
  bl : β < 1
  hp : 0 < p
  pl : p < 1
  rn : 0 ≤ r
  indicator : ∀ i y, H i y = 0 ∨ H i y = 1
  inactive : r = 0 → ∀ i y, H i y = 1

namespace Arm
variable {V : Type} [Fintype V] {p r : ℝ} (A : Arm V p r)

def Δ := A.ν.excess A.H p A.β
def ratio (i : V) := A.β / A.Δ i
def X (n : ℕ) := A.ν.overlap A.H n p A.β
def d := A.ν.multiplier A.H p A.β
def gain (n : ℕ) (θ : ℝ) (i v : V) := truncPower n (θ * (A.d i v * A.X n i v))
def charge (ξ θ : ℝ) (v : V) :=
  price r ξ (A.ν.mean (A.H v)) ((A.ν.escort (1+ξ)).mean (A.H v)) θ

lemma gain_nonneg (n : ℕ) (θ : ℝ) (i v : V) : 0 ≤ A.gain n θ i v := truncPower_nonneg _ _

lemma bounded (i y : V) : A.H i y ∈ Set.Icc (0:ℝ) 1 := by
  rcases A.indicator i y with a|a <;> simp [a]

lemma mean_le (ν : Weights V) (i : V) : ν.mean (A.H i) ≤ 1 :=
  ν.mean_le (fun y => (A.bounded i y).2)

lemma lower {i : V} (hi : 0 < A.Δ i) : p < A.ν.mean (A.H i) := by
  unfold Δ Weights.excess at hi
  linarith [A.bp]

lemma inactive_X (hr : r = 0) (n : ℕ) (i v : V) : A.X n i v = 0 := by
  have h : A.H = fun _ _ => 1 := funext (fun i => funext (A.inactive hr i))
  simp [X, Weights.overlap, Weights.cov, h, Weights.mean_const]

/-- Consequences of the separate optimizations of shift and probability. -/
structure Regular (μ : Weights V) (n : ℕ) (ξ : ℝ) : Prop where
  active : ∀ i, 0 < μ.mass i → 0 < A.Δ i
  variance : μ.mean (fun i => (A.ratio i-1)^2) ≤ 2/((n:ℝ)-1)
  dom : 0 < r → A.ν.Dominates (A.ν.escort (1+ξ))
  unit : ∀ v, 0 < μ.mass v → μ.mean (fun i => A.gain n 1 i v) ≤ unitBound p r ξ

end Arm
end Cert
end Overlaps
