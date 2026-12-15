module

public import Overlaps.Induction

/-! Positive mass of eligible vertices forces an upper bound on the
size of a counterexample. The constants can depend on the fixed plan. -/

@[expose] public section
noncomputable section
namespace Overlaps.Cert
open Real Finset
variable {V : Type} [Fintype V] [DecidableEq V] {s : Setting} (P : Plan s)

def density (C : Colour V) (W : Finset V) (t : Bool) (v : V) :=
  ((C.cut W t v).card:ℝ) / W.card

def Plan.eligible (C : Colour V) (W : Finset V) (t : ℝ) (v : V) :=
  P.p+2*t ≤ density C W true v ∧ (0 < s.u → P.z+2*t ≤ density C W false v)

def Plan.rate (k l : ℕ) := (P.a+P.e)*k + (P.b+P.c)*l

variable {P}
namespace Calibration
variable (K : Calibration P) (C : Colour V) (W : Finset V) (hw : W.Nonempty)

lemma uniform_adj (t : Bool) (v : V) :
    (Weights.uniform W hw).mean (fun y => if C.Adj t v y then 1 else 0) = density C W t v := by
  rw [Weights.uniform_mean, sum_boole]
  unfold density Colour.cut
  simp_rw [C.comm t v]

lemma uniform_red (v : V) :
    (Weights.uniform W hw).mean ((K.redF C).H v) = density C W true v := by
  simpa only [redF,colourFeature, K.rp.ne', ↓reduceIte] using uniform_adj C W hw true v

lemma uniform_blue (v : V) {t : ℝ} (ht : P.z+2*t ≤ 1)
    (h : 0 < s.u → P.z+2*t ≤ density C W false v) :
    P.z+2*t ≤ (Weights.uniform W hw).mean ((K.blueF C).H v) := by
  rcases s.hu.eq_or_lt with e|e
  · simpa [blueF,colourFeature,K.bzero.mpr e.symm,Weights.mean_const] using ht
  · have hb := mt K.bzero.mp e.ne'
    simp only [blueF,colourFeature,hb,↓reduceIte, uniform_adj]
    exact h e

omit [DecidableEq V] in
lemma base_row {p r t : ℝ} (f : Feature V p r) (u : Seed V) (ht : 0 ≤ t)
    (ht' : u.2.val = t) (n : ℕ) (i : V) (he : p+2*t ≤ u.1.mean (f.H i)) :
    (t*t)^n ≤ f.row n u i := by
  unfold Feature.row factor Weights.excess
  rw [ht']
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (le_max_of_le_left (by linarith only [he])) ht) _

def start (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : Seed V :=
  (Weights.uniform W hw, ⟨t,ht.le,ht'⟩)

lemma base_total {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (htz : P.z+2*t ≤ 1)
    (n : ℕ) (J : Finset V) (hj : J ⊆ W) (he : ∀ v ∈ J, P.eligible C W t v) :
    J.card * ((t*t)^n * (t*t)^n) ≤
      K.total C n W W (start W hw t ht ht') (start W hw t ht ht') := by
  let u := start W hw t ht ht'
  rw [← nsmul_eq_mul, ← sum_const]
  apply le_trans (b := ∑ i ∈ J, K.entry C n W W u u i)
  · apply sum_le_sum
    intro i hi
    rw [entry, ite_eq_left (And.intro (hj hi) (hj hi))]
    apply mul_le_mul _ _ (by positivity) (Feature.row_nn _ _ _ _)
    · apply base_row _ u ht.le rfl
      rw [show u.1 = Weights.uniform W hw from rfl, uniform_red]
      exact (he i hi).1
    · exact base_row _ u ht.le rfl n i (K.uniform_blue C W hw i htz (he i hi).2)
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ J) fun i _ _ => K.entry_nn _ _ _ _ _ _ i

lemma base_pen (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    -K.pen (start W hw t ht ht') (start W hw t ht ht') =
      (1+s.u)/s.w*log W.card := by
  have h1 := s.hw
  have h2 := K.ξp
  simp only [pen,start,Weights.penalty_uniform W hw _ K.ξp,r,b]
  field_simp
  ring

end Calibration

theorem Plan.abundance (P : Plan s) {t f : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (htz : P.z+2*t ≤ 1) (hf : 0 < f) :
    ∃ L : ℝ, ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Colour V) (W J : Finset V)
    (k l : ℕ) (M : ℝ), W.Nonempty → C.Bad W k l → Control P C W k l M →
    J ⊆ W → (∀ v ∈ J, P.eligible C W t v) → f*W.card ≤ J.card →
    (1+s.w+s.u)*log W.card ≤ (1+s.u)*M + P.rate k l + L := by
  obtain ⟨K⟩ := P.calibrate
  obtain ⟨D⟩ := K.scale_exists
  let g := (t*t)^D.n * (t*t)^D.n
  have hg : 0 < g := by unfold g; positivity
  refine ⟨s.w * (log (1/D.δ) - log (f*g)), ?_⟩
  intro V inst dec C W J k l M hw hbad hc hj he hcard
  let x := Calibration.start W hw t ht ht'
  have ha : allowed W K.r x := fun _ => Weights.uniform_carried W hw
  have hb : allowed W K.b x := fun _ => Weights.uniform_carried W hw
  have hub := D.upper hc le_rfl le_rfl (Subset.refl W) (Subset.refl W) hbad hbad ha hb
  have hlow : f*g*W.card ≤ K.total C D.n W W x x := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hcard hg.le).trans (K.base_total C W hw ht ht' htz D.n J hj he)
  have h := (mul_le_mul_of_nonneg_right hlow (exp_pos (-K.pen x x)).le).trans hub
  have hw' : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  have hlog := Real.log_le_log (by positivity) h
  have hδ := D.hδ
  unfold Calibration.Scale.limit at hlog
  rw [Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp,
      Real.log_mul (by positivity) hw'.ne', Real.log_mul (by positivity) (exp_pos _).ne',
      Real.log_exp,show -K.pen x x = _ from K.base_pen W hw t ht ht'] at hlog
  have hw'' := s.hw
  unfold allowance at hlog
  field_simp at hlog
  unfold Plan.rate
  linarith only [hlog]

end Overlaps.Cert
