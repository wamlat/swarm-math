module

public import Overlaps.Local

/-! Compact probability simplices and the cost of finite support. -/

@[expose] public section
noncomputable section
namespace Overlaps.Weights
open Real Finset Topology
variable {V : Type} [Fintype V]

instance : TopologicalSpace (Weights V) := TopologicalSpace.induced Weights.mass inferInstance

lemma continuous_mass (i : V) : Continuous (fun ν : Weights V => ν.mass i) :=
  (continuous_apply i).comp (show Continuous (Weights.mass (ι := V)) from continuous_induced_dom)

lemma mass_le_one (ν : Weights V) (i : V) : ν.mass i ≤ 1 :=
  (single_le_sum (f := ν.mass) (fun j _ => ν.nonneg j) (mem_univ i)).trans_eq ν.total

instance : CompactSpace (Weights V) := by
  have hi : IsInducing (Weights.mass (ι := V)) := ⟨rfl⟩
  rw [← isCompact_univ_iff, hi.isCompact_iff, Set.image_univ]
  have h : Set.range (Weights.mass (ι := V)) =
      {f : V → ℝ | ∀ i, f i ∈ Set.Icc 0 1} ∩ {f | ∑ i, f i = 1} := by
    ext f
    constructor
    · rintro ⟨ν,rfl⟩
      exact ⟨fun i => ⟨ν.nonneg i,ν.mass_le_one i⟩,ν.total⟩
    · rintro ⟨hf,hs⟩
      exact ⟨⟨f,fun i => (hf i).1,hs⟩,rfl⟩
  rw [h]
  exact (isCompact_pi_infinite (fun _ => isCompact_Icc)).inter_right
    (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)

lemma continuous_mean (f : V → ℝ) : Continuous (fun ν : Weights V => ν.mean f) :=
  continuous_finsetSum _ fun i _ => (continuous_mass i).mul continuous_const

def penaltyLog (ν : Weights V) (r ξ : ℝ) := r * log (ν.powerSum (1+ξ))

lemma continuous_penalty (r : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Continuous (fun ν : Weights V => ν.penaltyLog r ξ) := by
  have hf : Continuous (fun ν : Weights V => ν.powerSum (1+ξ)) :=
    continuous_finsetSum _ fun i _ => (continuous_mass i).rpow_const (fun _ => Or.inr (by linarith))
  exact continuous_const.mul (hf.log (fun ν => (ν.powerSum_pos _).ne'))


def carried (ν : Weights V) (Y : Finset V) := ∀ i, i ∉ Y → ν.mass i = 0

lemma carried_closed (Y : Finset V) : IsClosed {ν : Weights V | ν.carried Y} := by
  simp only [carried, Set.ofPred_forall]
  exact isClosed_iInter (fun i => isClosed_iInter (fun _ => isClosed_eq (continuous_mass i) continuous_const))

lemma carried_card {ν : Weights V} {Y : Finset V} (h : ν.carried Y) : 0 < (Y.card:ℝ) := by
  have hn : Y.Nonempty := by
    by_contra e
    have h0 : ∑ i, ν.mass i = 0 := sum_eq_zero fun i _ => h i (fun hi => e ⟨i,hi⟩)
    rw [ν.total] at h0
    norm_num at h0
  exact_mod_cast card_pos.mpr hn

lemma on_support {ν : Weights V} {Y : Finset V} (h : ν.carried Y) {f : ℝ → ℝ} (hf : f 0 = 0) :
    ∑ i ∈ Y, f (ν.mass i) = ∑ i, f (ν.mass i) := by
  apply sum_subset (subset_univ _)
  intro i _ hi
  rw [h _ hi,hf]

lemma penalty_support {ν : Weights V} {Y : Finset V} (h : ν.carried Y)
    {ξ r : ℝ} (hξ : 0 < ξ) (hr : 0 ≤ r) :
    -(r*ξ)*log Y.card ≤ ν.penaltyLog r ξ := by
  have hY := carried_card h
  have he : 0 < 1+ξ := by linarith
  have hs : (∑ _i ∈ Y, (Y.card:ℝ)⁻¹) = 1 := by
    rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hY.ne']
  have hj := (convexOn_rpow (show 1 ≤ 1+ξ by linarith)).map_sum_le (p := ν.mass)
    (fun i _ => inv_nonneg.mpr hY.le) hs (fun i _ => ν.nonneg i)
  simp only [smul_eq_mul, ← mul_sum] at hj
  have h1 : ∑ i ∈ Y, ν.mass i = 1 := (on_support h (f := id) rfl).trans ν.total
  have h2 : ∑ i ∈ Y, (ν.mass i)^(1+ξ) = ν.powerSum (1+ξ) :=
    on_support h (f := fun x => x^(1+ξ)) (zero_rpow he.ne')
  rw [h1,h2,mul_one,Real.rpow_add (by positivity), Real.rpow_one] at hj
  have hl := Real.log_le_log (Real.rpow_pos_of_pos (inv_pos.mpr hY) ξ)
    (le_of_mul_le_mul_left hj (inv_pos.mpr hY))
  rw [Real.log_rpow (inv_pos.mpr hY),Real.log_inv] at hl
  unfold penaltyLog
  linarith only [mul_le_mul_of_nonneg_left hl hr]

variable [DecidableEq V]
variable (Y : Finset V) (hY : Y.Nonempty)

def uniform (Y : Finset V) (hY : Y.Nonempty) : Weights V where
  mass i := if i ∈ Y then (Y.card:ℝ)⁻¹ else 0
  nonneg i := by split <;> positivity
  total := by
    have hp : 0 < (Y.card:ℝ) := by exact_mod_cast card_pos.mpr hY
    rw [sum_ite_mem univ Y (fun _ => (Y.card:ℝ)⁻¹),univ_inter,sum_const,nsmul_eq_mul,
      mul_inv_cancel₀ hp.ne']

lemma uniform_carried : (uniform Y hY).carried Y := by
  intro i hi
  simp [uniform,hi]

lemma uniform_mean (f : V → ℝ) :
    (uniform Y hY).mean f = (∑ i ∈ Y, f i) / Y.card := by
  unfold mean
  simp only [uniform,ite_mul,zero_mul]
  rw [sum_ite_mem,univ_inter,← mul_sum,div_eq_inv_mul]

lemma penalty_uniform (r : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    (uniform Y hY).penaltyLog r ξ = -(r*ξ)*log Y.card := by
  have hp : 0 < (Y.card:ℝ) := by exact_mod_cast card_pos.mpr hY
  have he : 0 < 1+ξ := by linarith
  have hf : (uniform Y hY).powerSum (1+ξ) = ((Y.card:ℝ)⁻¹)^ξ := by
    have h := on_support (uniform_carried Y hY) (f := fun x => x^(1+ξ)) (zero_rpow he.ne')
    rw [powerSum, ← h]
    calc
      _ = ∑ _i ∈ Y, ((Y.card:ℝ)⁻¹)^(1+ξ) := sum_congr rfl fun i hi => by simp [uniform,hi]
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,Real.rpow_add (by positivity),Real.rpow_one,
          ← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  rw [penaltyLog,hf,Real.log_rpow (by positivity),Real.log_inv]
  ring

end Overlaps.Weights
