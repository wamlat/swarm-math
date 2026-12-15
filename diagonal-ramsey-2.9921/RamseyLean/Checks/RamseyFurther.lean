import Subthree.RamseyBound

/-! Consequences of the verified asymptotic rate. The proof of the numerical
comparison uses a lower bound from the first twenty terms of the log series. -/
noncomputable section
namespace Subthree
open Overlaps Filter Real

theorem eventual_of_rate {b : ℝ} (h : exp (2*0.547979446) < b) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (ramseyNumber k k : ℝ) < b^k := by
  let f := fun k : ℕ => (ramseyNumber k k : ℝ) ^ (1/(k:ℝ))
  have root_eq {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 0 < (k:ℝ)) :
      (x ^ k) ^ (1/(k:ℝ)) = x := by
    rw [← Real.rpow_natCast_mul hx, mul_one_div_cancel hk.ne',Real.rpow_one]
  have hu : IsBoundedUnder (· ≤ ·) atTop f := by
    refine ⟨2.9921,?_⟩
    change ∀ᶠ k : ℕ in atTop, f k ≤ 2.9921
    filter_upwards [eventually_atTop.mpr ramsey_29921,eventually_gt_atTop 0] with k hk hk'
    have h0 : 0 < (k:ℝ) := by exact_mod_cast hk'
    exact (Real.rpow_lt_rpow (Nat.cast_nonneg _) hk (one_div_pos.mpr h0)).le.trans_eq
      (root_eq (by norm_num) h0)
  have hb := ((exp_pos _).trans h).le
  apply eventually_atTop.mp
  filter_upwards [eventually_lt_of_limsup_lt (ramsey_root_limsup.trans_lt h) hu,
    eventually_gt_atTop 0] with k hk hk'
  have h0 : 0 < (k:ℝ) := by exact_mod_cast hk'
  exact (Real.rpow_lt_rpow_iff (Nat.cast_nonneg _) (pow_nonneg hb k) (one_div_pos.mpr h0)).mp
    (hk.trans_eq (root_eq hb h0).symm)

set_option maxHeartbeats 1500000 in
theorem rate_decimal : exp (2*0.547979446) < 2.992050361433 := by
  have h := Real.sum_range_le_log_div (x := 1992050361433/3992050361433)
    (by norm_num) (by norm_num) 20
  rw [show (1+(1992050361433:ℝ)/3992050361433)/(1-1992050361433/3992050361433) =
    2.992050361433 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  rw [← Real.lt_log_iff_exp_lt (by norm_num)]
  norm_num
  linarith only [h]

theorem ramsey_2992050361433 :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (ramseyNumber k k : ℝ) < (2.992050361433 : ℝ)^k :=
  eventual_of_rate rate_decimal

end Subthree
end

/-! A constraint on changing the local prices in the proof of the Ramsey bound.
The neutral model lives on two outcomes with no Poisson points. This is a
result about the probability tests. It makes no graph realization claim. -/
noncomputable section
namespace Subthree.PriceLimit
open Ramsey MeasureTheory Real
open scoped ENNReal

def red (s : Setting) (a d : ℝ) := exp (-(a+log d)/s.w)
def blue (s : Setting) (c d : ℝ) := exp (-(c+s.u*log (1-d))/s.w)
def density (d : ℝ) (j : Bool) := if j then d else 1-d

def neutral (s : Setting) (a c d : ℝ) : Model Bool Unit where
  colour := id
  regular _ _ := 0
  residual _ _ := 0
  jump _ _ := 0
  colourMeas := measurable_id
  regMeas _ := measurable_const
  resMeas _ := measurable_const
  jumpMeas _ := measurable_const
  D j := if j then red s a d else blue s c d
  nonneg j := by cases j <;> exact (exp_pos _).le
  μ := Run.weightPrice s
  J j := Subthree.J (density d j)
  K j := Regular.cost (density d j)
  combined := exp (-(log d+s.u*log (1-d))/s.w)
  combinedNonneg := (exp_pos _).le

/-- The only ordered tuple of distinct points is the empty one, in every window. -/
def noPoints : Model.Lists Bool Unit
  | 0, _, _ => [fun _ => ()]
  | _+1, _, _ => []

def coin (p q : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal q • Measure.dirac false

variable {s : Setting} {a b c d e p q : ℝ}

lemma coin_prob (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p+q=1) :
    IsProbabilityMeasure (coin p q) := by
  constructor
  simp [coin,← ENNReal.ofReal_add hp hq,h]

lemma coin_hit (j : Bool) :
    (∫⁻ w, ENNReal.ofReal (payoff (some j) w 0) ∂coin p q) =
      ENNReal.ofReal (if j then p else q) := by
  cases j <;> simp [coin,lintegral_add_measure,lintegral_smul_measure,
    lintegral_dirac,payoff]

lemma density_ok (hd : 0 < d) (hd' : d < 1) (j : Bool) :
    0 < density d j ∧ density d j ≤ 1 := by
  cases j <;> simp [density] <;> constructor <;> linarith

lemma fee (s : Setting) (hd : 0 < d) (hd' : d < 1) (j : Bool) (r : Ratio) :
    1 ≤ exp (Run.weightPrice s j * Regular.cost (density d j) r.val) ∧
    1 ≤ exp (Run.weightPrice s j * Subthree.J (density d j) r.val) := by
  obtain ⟨hl,hu⟩ := density_ok hd hd' j
  have hr : 0 ≤ (r.val:ℝ) := by exact_mod_cast r.property.1
  have hr' : (r.val:ℝ) < 1 := by exact_mod_cast r.property.2
  exact ⟨one_le_exp_iff.mpr (mul_nonneg (Run.weightPrice_nn s j)
    (Regular.cost_nn hl hr hr')),one_le_exp_iff.mpr
    (mul_nonneg (Run.weightPrice_nn s j) (Numeric.J_nn hl hu hr hr'))⟩

lemma neutral_prices (hd : 0 < d) (hd' : d < 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : p+q=1) (hr : p ≤ red s a d) (hb : q ≤ blue s c d) :
    (neutral s a c d).AllPrices (coin p q) 0 noPoints := by
  let := coin_prob hp hq ht
  have h0 (m : Mode) (w : Bool) : (neutral s a c d).score m w = 0 := by
    cases m <;> simp [Model.score,Mode.eval,Model.totalScore,neutral]
  have weight (j : Bool) : (if j then p else q) ≤ (neutral s a c d).D j := by
    cases j
    · exact hb
    · exact hr
  constructor
  · have ht' : 1 ≤ (neutral s a c d).combined := by
      exact one_le_exp_iff.mpr (div_nonneg (neg_nonneg.mpr
        (add_nonpos (log_nonpos hd.le hd'.le)
          (mul_nonpos_of_nonneg_of_nonpos s.hu (log_nonpos (by linarith) (by linarith))))) s.hw.le)
    simp only [Model.Ordinary,h0,Mode.which,payoff,true_or,↓reduceIte,exp_zero,Model.cost,
      lintegral_const,measure_univ,mul_one]
    exact ENNReal.ofReal_mono ht'
  intro j r
  have bound {v : ℝ} (hv : 1 ≤ v) :
      (∫⁻ w, ENNReal.ofReal (payoff (some j) w 0) ∂coin p q) ≤
        ENNReal.ofReal ((neutral s a c d).D j*v) := by
    rw [coin_hit]
    exact ENNReal.ofReal_mono ((weight j).trans
      (le_mul_of_one_le_right ((neutral s a c d).nonneg j) hv))
  refine ⟨?_,?_,?_⟩
  · simp only [Model.Ordinary,h0,Mode.which,Model.cost]
    exact bound (fee s hd hd' (!j) r).1
  · simp only [Model.Ordinary,h0,Mode.which,payoff,true_or,↓reduceIte,exp_zero,Model.cost,
      lintegral_const,measure_univ,mul_one]
    exact ENNReal.ofReal_mono (fee s hd hd' j r).1
  · intro k h _ _ _
    cases k with
    | zero =>
      simpa [Model.totalScore,noPoints,Tally.sum,productTest,neutral]
        using bound (fee s hd hd' (!j) r).2
    | succ k => simp [Tally.sum,noPoints]

theorem law_of_sum (hd : 0 < d) (hd' : d < 1) (h : 1 ≤ red s a d + blue s c d) :
    ∃ ρ : Measure Bool, IsProbabilityMeasure ρ ∧ (neutral s a c d).AllPrices ρ 0 noPoints := by
  have ht := zero_lt_one.trans_le h
  have hr : 0 ≤ red s a d := (exp_pos _).le
  have hb : 0 ≤ blue s c d := (exp_pos _).le
  have hp := div_nonneg hr ht.le
  have hq := div_nonneg hb ht.le
  have e := (div_self ht.ne')
  rw [add_div] at e
  exact ⟨_,coin_prob hp hq e,neutral_prices hd hd' hp hq e
    (div_le_self hr h) (div_le_self hb h)⟩

/-- A price vector must pay at least log 2 per colour in total row cost,
after paying separately for the two column densities. -/
lemma prices {L K : ℝ} (hL : L ≤ -log d) (hK : K ≤ -log (1-d))
    (h : red s a d + blue s c d < 1) :
    L ≤ a ∧ s.u*K ≤ c ∧ L + s.u*K + 1.386*s.w ≤ a+c := by
  have hr : 0 < red s a d := exp_pos _
  have hb : 0 < blue s c d := exp_pos _
  have hx : red s a d < 1 := by linarith
  have hy : blue s c d < 1 := by linarith
  have hp : red s a d * blue s c d < 1/4 := by
    nlinarith [sq_nonneg (red s a d - blue s c d),
      mul_lt_mul_of_pos_right h (add_pos hr hb)]
  rw [red,exp_lt_one_iff,div_lt_iff₀ s.hw,zero_mul] at hx
  rw [blue,exp_lt_one_iff,div_lt_iff₀ s.hw,zero_mul] at hy
  have hK' := mul_le_mul_of_nonneg_left hK s.hu
  refine ⟨by linarith only [hx,hL],by linarith only [hy,hK'],?_⟩
  have h4 : (1:ℝ)/4 = exp (-(log 2+log 2)) := by
    rw [exp_neg,exp_add,exp_log (by norm_num)]
    norm_num
  rw [red,blue,← exp_add,h4,exp_lt_exp,← add_div,div_lt_iff₀ s.hw] at hp
  linarith only [hp,hL,hK',s.hw,mul_le_mul_of_nonneg_right log_two_gt_d9.le s.hw.le]

/-- One orientation of a local certificate. We only ask for the two
support inequalities at 0.15. All other positive knots may be dropped.
Here g is the height of the profile at 0.15. -/
def Offer (l d f g : ℝ) : Prop :=
  ∃ (s : Setting) (a b c e : ℝ), 0 ≤ b ∧ 0 ≤ e ∧
    g ≤ 0.15*a+0.85*b ∧ s.u*g ≤ 0.15*c+0.85*e ∧
    0 < margin s.w s.u a b c e l f ∧
    ¬ ∃ ρ : Measure Bool, IsProbabilityMeasure ρ ∧ (neutral s a c d).AllPrices ρ 0 noPoints

variable {l f g L K z v m T : ℝ}

/-- Lower bounds that will be independent of the local choice of weights. -/
structure Estimate (l d g T L K z v m : ℝ) : Prop where
  lo : 0 ≤ l
  hi : l ≤ 1
  den : 0 < d
  den' : d < 1
  redLog : L ≤ -log d
  blueLog : K ≤ -log (1-d)
  support : (z = 0 ∧ v = 0) ∨ (z = 3/17 ∧ 0.85*v ≤ g)
  nonneg : 0 ≤ m
  redMin : m ≤ (1-l)-z*l
  blueMin : m ≤ l-z*(1-l)
  first : T ≤ ((1-l)-z*l)*L+l*v
  second : T ≤ (l-z*(1-l))*K+(1-l)*v
  row : T ≤ 1.386*m

lemma Estimate.swap (h : Estimate l d g T L K z v m) :
    Estimate (1-l) (1-d) g T K L z v m := by
  refine ⟨sub_nonneg.mpr h.hi,sub_le_self _ h.lo,sub_pos.mpr h.den',
    sub_lt_self _ h.den,h.blueLog,?_,h.support,h.nonneg,?_,?_,?_,?_,h.row⟩
  · simpa using h.redLog
  · simpa using h.blueMin
  · simpa using h.redMin
  · simpa using h.second
  · simpa using h.first

lemma Estimate.floor (h : Estimate l d g T L K z v m) (o : Offer l d f g) : T < f := by
  obtain ⟨s,a,b,c,e,hb,he,hb',he',hpay,hex⟩ := o
  have hn : red s a d + blue s c d < 1 :=
    lt_of_not_ge fun hs => hex (law_of_sum h.den h.den' hs)
  obtain ⟨ha,hc,hs⟩ := prices h.redLog h.blueLog hn
  have supp : v ≤ z*a+b ∧ s.u*v ≤ z*c+e := by
    rcases h.support with ⟨rfl,rfl⟩|⟨rfl,hv⟩
    · simpa using And.intro hb he
    · exact ⟨by linarith,by linarith only [he',mul_le_mul_of_nonneg_left hv s.hu]⟩
  have weight : 0 < 1+s.w+s.u := by linarith only [s.hw,s.hu]
  apply lt_of_mul_lt_mul_left _ weight.le
  unfold margin at hpay
  linarith only [hpay,h.first,mul_le_mul_of_nonneg_left h.second s.hu,
    mul_le_mul_of_nonneg_left h.row s.hw.le,mul_le_mul_of_nonneg_left hs h.nonneg,
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h.redMin),
    mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h.blueMin),
    mul_le_mul_of_nonneg_left supp.1 h.lo,mul_le_mul_of_nonneg_left supp.2 (sub_nonneg.mpr h.hi)]

/-- The 400-step format of the profile. At each step we need only its
right endpoint. The slope test has exactly the form used in Subthree.Criterion.
The endpoint height and all other heights may vary. -/
def coord (i : ℕ) : ℝ := (i:ℝ)/400

def slopeAt (F : ℕ → ℝ) (i : ℕ) := F i+(400-(i:ℝ))*(F (i+1)-F i)

def Cover (F : ℕ → ℝ) : Prop :=
  0.014 ≤ F 4 ∧ ∀ i : ℕ, 4 ≤ i → i < 200 → ∀ d : ℝ, 0 < d → d < 1 →
    1-exp (-slopeAt F i) ≤ d →
      Offer (coord (i+1)) d (F (i+1)) (F 60) ∨
      Offer (1-coord (i+1)) (1-d) (F (i+1)) (F 60)

def lineAt (A B l : ℝ) := (1-l)*A+l*B

variable {F : ℕ → ℝ} {i : ℕ} {A B : ℝ}

lemma Cover.step (hc : Cover F) (hi : 4 ≤ i) (hi' : i < 200)
    (hprev : lineAt A B (coord i) ≤ F i)
    (h : Estimate (coord (i+1)) d (F 60) (lineAt A B (coord (i+1))) L K z v m)
    (hk : B ≤ K) : lineAt A B (coord (i+1)) < F (i+1) := by
  by_cases hd : 1-exp (-slopeAt F i) ≤ d
  · rcases hc.2 i hi hi' d h.den h.den' hd with o|o
    · exact h.floor o
    · exact h.swap.floor o
  have hx : exp (-slopeAt F i) < 1-d := by linarith
  have he := Real.log_lt_log (exp_pos _) hx
  rw [log_exp] at he
  have hs : B < slopeAt F i := by linarith only [hk,h.blueLog,he]
  have hu : (i:ℝ) < 200 := by exact_mod_cast hi'
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 400-(i:ℝ) by linarith)
  have ht := mul_le_mul_of_nonneg_left hprev (show 0 ≤ 399-(i:ℝ) by linarith)
  unfold slopeAt at hs
  unfold lineAt coord at ht ⊢
  push_cast
  linarith only [hs,ht]

lemma Cover.propagate (hc : Cover F) {start stop : ℕ} (hlo : 4 ≤ start) (hhi : stop ≤ 200)
    (hstart : lineAt A B (coord start) ≤ F start)
    (hstep : ∀ l : ℝ, coord start ≤ l → l ≤ coord stop →
      ∃ d L K z v m, Estimate l d (F 60) (lineAt A B l) L K z v m ∧ B ≤ K)
    (hrange : start ≤ stop) : lineAt A B (coord stop) ≤ F stop := by
  suffices ∀ i : ℕ, start ≤ i → i ≤ stop → lineAt A B (coord i) ≤ F i from
    this stop hrange le_rfl
  intro i hi
  induction i,hi using Nat.le_induction with
  | base => exact fun _ => hstart
  | succ i hi ih =>
    intro hu
    have hm {r t : ℕ} (ht : r ≤ t) : coord r ≤ coord t :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (by norm_num)
    obtain ⟨_,_,_,_,_,_,he,hk⟩ :=
      hstep (coord (i+1)) (hm (by omega)) (hm hu)
    exact (hc.step (by omega) (by omega) (ih (by omega)) he hk).le

lemma neg_log_floor (hd : 0 < d) (hu : d < 1) :
    let t := (1-d)/(1+d)
    2*(t+t^3/3+t^5/5) ≤ -log d := by
  let t := (1-d)/(1+d)
  have ht : t < 1 := (div_lt_one (by linarith : (0:ℝ) < 1+d)).mpr (by linarith)
  have ht' : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu.le) (by linarith)
  have e : (1+t)/(1-t) = d⁻¹ := by
    rw [div_eq_iff (by linarith : (1:ℝ)-t ≠ 0)]
    unfold t
    field_simp
    ring
  have h := Real.sum_range_le_log_div ht' ht 3
  rw [e, log_inv] at h
  norm_num [Finset.sum_range_succ] at h
  change 2*(t+t^3/3+t^5/5) ≤ -log d
  linarith only [h]

lemma log_bound (hd : 0 < d) (hu : d < 1)
    (h : let t := (1-d)/(1+d)
         L ≤ 2*(t+t^3/3+t^5/5)) : L ≤ -log d :=
  le_trans h (neg_log_floor hd hu)

lemma Cover.small (hc : Cover F) : 0.207 ≤ F 60 := by
  have h0 : lineAt 0 1.38 (coord 4) ≤ F 4 := by
    norm_num [lineAt,coord]
    linarith only [hc.1]
  have h1 : lineAt 0 1.38 (coord 60) ≤ F 60 := by
    refine hc.propagate (by decide) (by decide) h0 ?_ (by decide)
    intro l hl hu
    norm_num [coord] at hl hu
    refine ⟨0.78,0.248,1.38,0,0,l,?_,le_rfl⟩
    refine ⟨by linarith,by linarith,by norm_num,by norm_num,?_,?_,
      .inl ⟨rfl,rfl⟩,by linarith,?_,?_,?_,?_,?_⟩
    · apply log_bound <;> norm_num
    · apply log_bound <;> norm_num
    all_goals try unfold lineAt
    all_goals linarith
  norm_num [lineAt,coord] at h1
  linarith only [h1]

lemma Cover.middle (hc : Cover F) : 0.322 ≤ F 140 := by
  have h0 : lineAt 0 0.92 (coord 4) ≤ F 4 := by
    norm_num [lineAt,coord]
    linarith only [hc.1]
  have h1 : lineAt 0 0.92 (coord 140) ≤ F 140 := by
    refine hc.propagate (by decide) (by decide) h0 ?_ (by decide)
    intro l hl hu
    norm_num [coord] at hl hu
    refine ⟨0.604,0.5,0.92,0,0,l,?_,le_rfl⟩
    refine ⟨by linarith,by linarith,by norm_num,by norm_num,?_,?_,
      .inl ⟨rfl,rfl⟩,by linarith,?_,?_,?_,?_,?_⟩
    · apply log_bound <;> norm_num
    · apply log_bound <;> norm_num
    all_goals try unfold lineAt
    all_goals linarith
  norm_num [lineAt,coord] at h1
  linarith only [h1]

lemma Cover.midpoint (hc : Cover F) : 0.814 ≤ 2*F 200 := by
  have h0 : lineAt 0.121 0.693 (coord 140) ≤ F 140 := by
    norm_num [lineAt,coord]
    linarith only [hc.middle]
  have h1 : lineAt 0.121 0.693 (coord 200) ≤ F 200 := by
    refine hc.propagate (by decide) (by decide) h0 ?_ (by decide)
    intro l hl hu
    norm_num [coord] at hl hu
    have hlog : 0.693 ≤ -log 0.5 := by
      rw [show (0.5:ℝ) = 2⁻¹ by norm_num,log_inv]
      linarith only [log_two_gt_d9]
    refine ⟨0.5,0.693,0.693,3/17,0.2435,l-3/17*(1-l),?_,le_rfl⟩
    refine ⟨by linarith,by linarith,by norm_num,by norm_num,hlog,?_,
      .inr ⟨rfl,by linarith only [hc.small]⟩,?_,?_,le_rfl,?_,?_,?_⟩
    · rw [show (1:ℝ)-0.5=0.5 by norm_num]
      exact hlog
    all_goals try unfold lineAt
    all_goals linarith
  norm_num [lineAt,coord] at h1
  linarith only [h1]

theorem Cover.base_floor (hc : Cover F) : 2.256 < exp (2*F 200) := by
  apply lt_of_lt_of_le _ (exp_le_exp.mpr hc.midpoint)
  have h := (abs_le.mp (Real.exp_bound (x := 0.814) (by norm_num) (n := 8) (by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

end Subthree.PriceLimit
end

#check Subthree.ramsey_2992050361433
#check Subthree.PriceLimit.law_of_sum
#check Subthree.PriceLimit.Cover.base_floor
#print axioms Subthree.ramsey_2992050361433
#print axioms Subthree.PriceLimit.law_of_sum
#print axioms Subthree.PriceLimit.Cover.base_floor
