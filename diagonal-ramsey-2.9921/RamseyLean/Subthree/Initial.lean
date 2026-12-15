import Subthree.Descent

/-! Uniform seeds and an explicit error budget at scale τ = ⌊γN⌋. -/
noncomputable section
namespace Subthree
open Overlaps Real Finset Filter
open Overlaps.Cert (Seed Feature allowed colourFeature factor density log_size)
variable {V : Type} [Fintype V] [DecidableEq V] {s : Setting} (P : Plan s)

def Plan.eligible (C : Colour V) (W : Finset V) (t : ℝ) (v : V) :=
  P.p+2*t ≤ density C W true v ∧ (0 < s.u → P.z+2*t ≤ density C W false v)

def Plan.rate (k l : ℕ) := (P.a+P.e)*k + (P.b+P.c)*l

variable {P}
namespace Scale
variable (K : Scale P) (C : Colour V) (W : Finset V) (hw : W.Nonempty)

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
    (J : Finset V) (hj : J ⊆ W) (he : ∀ v ∈ J, P.eligible C W t v) :
    J.card * ((t*t)^K.n * (t*t)^K.n) ≤
      K.total C W W (start W hw t ht ht') (start W hw t ht ht') := by
  let u := start W hw t ht ht'
  rw [← nsmul_eq_mul, ← sum_const]
  apply le_trans (b := ∑ i ∈ J, K.entry C W W u u i)
  · apply sum_le_sum
    intro i hi
    rw [entry, ite_eq_left (And.intro (hj hi) (hj hi))]
    apply mul_le_mul _ _ (by positivity) (Feature.row_nn _ _ _ _)
    · apply base_row _ u ht.le rfl
      rw [show u.1 = Weights.uniform W hw from rfl, uniform_red]
      exact (he i hi).1
    · exact base_row _ u ht.le rfl K.n i (K.uniform_blue C W hw i htz (he i hi).2)
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ J) fun i _ _ => K.entry_nn _ _ _ _ _ i

lemma base_pen (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    (1+s.u)/s.w*log W.card - 2*K.δ*log W.card ≤
      -K.pen (start W hw t ht ht') (start W hw t ht ht') := by
  let a := start W hw t ht ht'
  have h1 : 1 ≤ (W.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  have hu : a.1.carried W := Weights.uniform_carried W hw
  have he := K.loss_le a a hu hu
  have hh : K.normCost a a = -((1+s.u)/s.w)*log W.card := by
    simp only [normCost,a,start,Weights.penalty_uniform W hw _ K.xp,
      Weights.penalty_uniform W hw _ K.yp,K.rx,K.by_eq,add_div]
    ring
  change _ ≤ -(K.normCost a a + K.loss (support a) (support a))
  rw [hh]
  unfold loss at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_right K.du (Real.log_nonneg h1)]

end Scale

lemma Plan.choose_scale (P : Plan s) {γ q : ℝ} (hg : 0 < γ) (hq : 0 < q)
    (ha : P.Admissible) : ∀ᶠ N : ℕ in atTop, ∃ K : Scale P, K.δ ≤ q ∧ K.n ≤ γ*N ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Colour V)
        (W : Finset V), W.Nonempty → C.Bad W N N → log W.card ≤ N → K.Small C W (q*N) := by
  let c := min q (exp (-2/γ))
  obtain ⟨δ,hd,hdq,h⟩ := ha q hq
  have hw := s.hw
  have hu := s.hu
  have hbig := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop ((3 + 1/s.w + s.u/s.w)/γ))
  filter_upwards [h γ c hg (lt_min hq (exp_pos _)),hbig] with N hn hn'
  have ht := (div_lt_iff₀ hg).mp hn'
  have hf := Nat.lt_floor_add_one (γ*(N:ℝ))
  have hu' : 0 ≤ s.u/s.w := by positivity
  have hw' : 0 ≤ 1/s.w := by positivity
  let K : Scale P := ⟨⌊γ*(N:ℝ)⌋₊,δ,by
    exact_mod_cast (show (1:ℝ) < ⌊γ*(N:ℝ)⌋₊ by linarith),hd,by linarith,by linarith⟩
  have hh : γ*(N:ℝ)/2 ≤ K.n := by
    change _ ≤ (⌊γ*(N:ℝ)⌋₊:ℝ)
    linarith
  refine ⟨K,hdq,Nat.floor_le (by positivity),?_⟩
  intro V ft de C W hW hb hl Y hy Z hz a b hm hp
  by_contra! hlarge
  have hpos : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr hW
  exact hn K rfl rfl C W Y Z a b
    (Scale.witness_of_large hg hq hh hb hy hz hpos hl hm hp hlarge)

set_option maxHeartbeats 900000 in
theorem Plan.abundance (P : Plan s) (ha : P.Admissible) {t f η : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (htz : P.z+2*t ≤ 1) (hf : 0 < f) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Colour V) (W J : Finset V)
    (k l : ℕ) (M : ℝ), N₀ ≤ k+l → W.Nonempty → C.Bad W k l → Control P C W k l M →
    J ⊆ W → (∀ v ∈ J, P.eligible C W t v) → f*W.card ≤ J.card →
    (1+s.w+s.u)*log W.card ≤ (1+s.u)*M + P.rate k l + η*((k:ℝ)+l) - s.w*log f := by
  let q := η/(4*s.w)
  let γ := q/(1+4*|log t|)
  have hw' := s.hw
  have hq : 0 < q := by unfold q; positivity
  have hg : 0 < γ := by unfold γ; positivity
  obtain ⟨N₀,hN⟩ := eventually_atTop.1 (P.choose_scale hg hq ha)
  refine ⟨N₀,?_⟩
  intro V ft de C W J k l M hn hw hbad hc hj he hcard
  obtain ⟨K,hd,htau,hsmall⟩ := hN (k+l) hn
  have hlog := log_size hbad hw
  have hbad' : C.Bad W (k+l) (k+l) :=
    ⟨fun X hx hm => (hbad.1 X hx hm).trans_le (Nat.le_add_right _ _),
     fun X hx hm => (hbad.2 X hx hm).trans_le (Nat.le_add_left _ _)⟩
  have hs := hsmall C W hw hbad' (by rw [Nat.cast_add]; exact hlog)
  let x := Scale.start W hw t ht ht'
  have h1 : allowed W K.r x := fun _ => Weights.uniform_carried W hw
  have h2 : allowed W K.b x := fun _ => Weights.uniform_carried W hw
  have hub := Scale.upper hs hc le_rfl le_rfl (Subset.refl W) (Subset.refl W) hbad hbad h1 h2
  let g := (t*t)^K.n * (t*t)^K.n
  have hg' : 0 < g := by unfold g; positivity
  have hlow : f*g*W.card ≤ K.total C W W x x := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hcard hg'.le).trans (K.base_total C W hw ht ht' htz J hj he)
  have h := (mul_le_mul_of_nonneg_right hlow (exp_pos (-K.pen x x)).le).trans hub
  have hw'' : 1 ≤ (W.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  have hwpos : 0 < (W.card:ℝ) := zero_lt_one.trans_le hw''
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (exp_pos _).ne',
      Real.log_mul (by positivity) hwpos.ne',Real.log_mul hf.ne' hg'.ne',
      Real.log_mul (exp_pos _).ne' (exp_pos _).ne', log_exp,log_exp,log_exp] at hh
  have hglog : log g = 4*K.n*log t := by
    unfold g
    rw [log_mul (by positivity) (by positivity),log_pow,log_mul ht.ne' ht.ne']
    ring
  rw [hglog,Nat.cast_add] at hh
  rw [Nat.cast_add] at htau
  have step : γ*(1+4*|log t|) = q := div_mul_cancel₀ _ (by positivity)
  have htlog : -(q*((k:ℝ)+l)) ≤ 4*K.n*log t := by
    have hv := mul_le_mul_of_nonneg_right htau (abs_nonneg (log t))
    have hn' := mul_le_mul_of_nonneg_left (neg_le_abs (log t)) (Nat.cast_nonneg K.n)
    rw [← step]
    linarith only [hv,hn', mul_nonneg hg.le (show 0 ≤ (k:ℝ)+l by positivity)]
  have hδ := mul_le_mul hd hlog (Real.log_nonneg hw'') hq.le
  have hpen : (1+s.u)/s.w*log W.card - 2*K.δ*log W.card ≤ -K.pen x x :=
    K.base_pen W hw t ht ht'
  have hfinal : log f + log W.card + (1+s.u)/s.w*log W.card ≤
      4*q*((k:ℝ)+l) + allowance P M k l k l := by
    linarith only [hh,hpen,hδ,htlog]
  unfold allowance q at hfinal
  field_simp at hfinal
  unfold rate
  linarith only [hfinal]

end Subthree
