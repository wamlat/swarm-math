module

public import Overlaps.Rows

/-! Uniform estimates after conditioning on rows with good shift ratios. -/

@[expose] public section
noncomputable section
namespace Overlaps.Cert
open Real
namespace Arm
variable {V : Type} [Fintype V] {p r ξ k τ : ℝ} {n : ℕ} (A : Arm V p r)
  {μ : Weights V} {G : V → Prop} [DecidablePred G]

abbrev Typical (ξ τ : ℝ) (v : V) :=
  |(A.ν.escort (1+ξ)).mean (A.H v) - A.ν.mean (A.H v)| ≤ τ

lemma cost_le {θ c : ℝ} (hc : CostCap p r ξ τ θ c) {v : V}
    (hv : 0 < A.Δ v) (ht : A.Typical ξ τ v) : A.charge ξ θ v ≤ c :=
  hc.cap _ _ (A.lower hv).le (A.mean_le _ _) ht

lemma gram (G : V → Prop) [DecidablePred G] (n : ℕ) :
    Gram (fun i v : Subtype G => A.X n i.val v.val) :=
  A.ν.overlap_gram (fun (i : Subtype G) => A.H i.val) n A.hp.le A.bp

structure Sample (μ : Weights V) (G : V → Prop) [DecidablePred G] (n : ℕ) (ξ k : ℝ) : Prop where
  regular : A.Regular μ n ξ
  mass : 1/2 ≤ μ.kept G
  pos : ∀ i, G i → 0 < μ.mass i
  close : ∀ i, G i → |A.ratio i-1| ≤ k/3
  small : k ≤ 1/2

namespace Sample
variable {A}

lemma good (H : A.Sample μ G n ξ k) (i : Subtype G) : 0 < A.Δ i.val :=
  H.regular.active _ (H.pos _ i.property)

lemma multiplier (H : A.Sample μ G n ξ k) (i v : Subtype G) :
    |A.d i.val v.val - 1| ≤ k := by
  have h := A.ν.multiplier_close A.H A.hp.le A.bp (H.good i) (H.good v)
    (H.close i.val i.property) (H.close v.val v.property)
  exact h.trans (by linarith)

lemma moment (H : A.Sample μ G n ξ k) (h : 0 < μ.kept G) :
    (μ.restrict G h).avg (fun i v =>
      truncPower n (A.d i.val v.val * A.X n i.val v.val)) ≤ 2*unitBound p r ξ := by
  rw [Weights.avg_columns]
  apply Weights.mean_le
  intro v
  have ha := μ.restrict_mean G h (fun i => A.gain n 1 i v.val)
    (fun i => A.gain_nonneg n 1 i v.val)
  have hb := ha.trans (H.regular.unit v.val (H.pos _ v.property))
  simp only [gain,one_mul] at hb
  apply le_of_mul_le_mul_left _ h
  have hu : 0 < unitBound p r ξ := exp_pos _
  linarith only [hb,mul_le_mul_of_nonneg_right H.mass hu.le]

lemma typical (H : A.Sample μ G n ξ k) (h : 0 < μ.kept G) (hn : 0 < n)
    (hk : 0 < k) (ht : 0 < τ)
    (hbig : 24 * unitBound p r ξ / (n:ℝ) ≤ (τ*k/6)^4)
    :
    (μ.restrict G h).lost (fun i => A.Typical ξ τ i.val) ≤ k/2 := by
  rcases A.rn.eq_or_lt with e|e
  · have hall (i : V) : A.Typical ξ τ i := by
      have hi : A.H i = fun _ => 1 := funext (A.inactive e.symm i)
      simp [Typical,hi,Weights.mean_const,ht.le]
    simp [Weights.lost,hall,Weights.mean_const]
    positivity
  let W := fun (i : Subtype G) => A.H i.val
  let d := fun (i v : Subtype G) => A.d i.val v.val
  have hd : ∀ i v, 1/2 ≤ d i v := by
    intro i v
    unfold d
    linarith only [(abs_le.mp (H.multiplier i v)).1, H.small]
  have hm := (μ.restrict G h).covariance_bound A.ν W hn A.hp.le A.bp d hd (H.moment h)
  have hf : A.β*(p+2*A.β) ≤ 3 := by
    have ha := A.bp
    have hp := A.hp
    have hb := A.bl
    have h1 := A.pl
    nlinarith only [mul_le_mul hb.le (show p+2*A.β ≤ 3 by linarith)
      (show 0 ≤ p+2*A.β by positivity) (by norm_num : (0:ℝ) ≤ 1)]
  have hu : 0 < unitBound p r ξ := exp_pos _
  have hm' := hm.trans (le_trans (div_le_div_of_nonneg_right
    (show 4*(2*unitBound p r ξ)*(A.β*(p+2*A.β)) ≤ 24*unitBound p r ξ by
      linarith only [mul_le_mul_of_nonneg_left hf hu.le]) (Nat.cast_nonneg n)) hbig)
  have ha := (μ.restrict G h).atypical_mass A.ν (A.ν.escort (1+ξ)) W
    (fun i => A.bounded i.val) (H.regular.dom e) (by positivity : 0 < τ*k/6) ht hm'
  rw [show 3*(τ*k/6)/τ = k/2 by field_simp; ring] at ha
  unfold Weights.lost
  exact ha

end Sample
end Arm

lemma good_mass {V : Type} [Fintype V] {μ : Weights V} {p q r b ξ k : ℝ}
    {A : Arm V p r} {B : Arm V q b} {n : ℕ}
    (hA : A.Regular μ n ξ) (hB : B.Regular μ n ξ)
    (hk : 0 < k) (hk' : k ≤ 1/2)
    (hv : 2/((n:ℝ)-1)/(k/3)^2 ≤ k/2) :
    ∃ (G : V → Prop) (_ : DecidablePred G), 1-k ≤ μ.kept G ∧
      A.Sample μ G n ξ k ∧ B.Sample μ G n ξ k := by
  let G := fun i => 0 < μ.mass i ∧ |A.ratio i-1| ≤ k/3 ∧ |B.ratio i-1| ≤ k/3
  have ha := (μ.lost_variance A.ratio (by positivity : 0 < k/3)).trans
    ((div_le_div_of_nonneg_right hA.variance (by positivity)).trans hv)
  have hb := (μ.lost_variance B.ratio (by positivity : 0 < k/3)).trans
    ((div_le_div_of_nonneg_right hB.variance (by positivity)).trans hv)
  have h1 := μ.lost_union (fun i => |A.ratio i-1| ≤ k/3) (fun i => |B.ratio i-1| ≤ k/3)
  have h2 := μ.lost_union (fun i => 0 < μ.mass i)
    (fun i => |A.ratio i-1| ≤ k/3 ∧ |B.ratio i-1| ≤ k/3)
  have hm : 1-k ≤ μ.kept G := by
    unfold Weights.kept G
    linarith only [ha,hb,h1,h2,μ.positive_lost]
  have hm' : 1/2 ≤ μ.kept G := by linarith
  exact ⟨G,inferInstance,hm,⟨hA,hm',fun _ h => h.1,fun _ h => h.2.1,hk'⟩,
    ⟨hB,hm',fun _ h => h.1,fun _ h => h.2.2,hk'⟩⟩

end Overlaps.Cert
