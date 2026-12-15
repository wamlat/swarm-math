import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
/-!
# A conditional transfer for two-colour graph scores

The end of this file, Ramsey.graph_to_law, states the result in terms of
Model.AllPrices. Inputs records what has to be established for a sequence of
graphs. No theorem here asserts that score maxima meet these hypotheses.
The paper explains the application in Sections 26, 33, 51 and 53.
-/
open MeasureTheory Filter Topology Set
open scoped ENNReal symmDiff
noncomputable section
namespace Ramsey


/-! A countable algebra is used twice, for row types and for ordered marks. -/
structure Codes (X : Type) [m : MeasurableSpace X] where
  sets : Set (Set X)
  ring : IsSetRing sets
  all : univ ∈ sets
  count : sets.Countable
  generates : m = MeasurableSpace.generateFrom sets

variable {X : Type} [MeasurableSpace X]

theorem Codes.meas (C : Codes X) {a : Set X} (ha : a ∈ C.sets) :
    MeasurableSet a :=
  (show MeasurableSpace.generateFrom C.sets ≤ ‹MeasurableSpace X› from
    C.generates.ge) a (MeasurableSpace.measurableSet_generateFrom ha)

private lemma gap (μ : Measure X) (s t : Set X) :
    μ s ≤ μ t + μ (t ∆ s) := by
  refine (measure_mono ?_).trans (measure_union_le t (t ∆ s))
  intro x hx
  by_cases h : x ∈ t
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨hx,h⟩)

/-- Domination on an algebra implies domination of finite measures. -/
theorem Codes.dominate (C : Codes X) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ s ∈ C.sets, μ s ≤ ν s) : μ ≤ ν := by
  refine Measure.le_iff.mpr fun s hs => ENNReal.le_of_forall_pos_le_add fun ε he _ => ?_
  have cover : ∃ D : Set (Set X), D.Countable ∧ D ⊆ C.sets ∧ (ν + μ) (⋃₀ D)ᶜ = 0 :=
    ⟨C.sets,C.count,Subset.rfl,by simp [sUnion_eq_univ_iff.mpr (fun x => ⟨univ,C.all,mem_univ x⟩)]⟩
  obtain ⟨t, ht, hδ⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    C.ring cover C.generates hs (ENNReal.coe_pos.mpr he)
  have h' := gap ν t s
  rw [symmDiff_comm s t] at h'
  calc
    μ s ≤ μ t + μ (t ∆ s) := gap _ _ _
    _ ≤ (ν s + ν (t ∆ s)) + μ (t ∆ s) :=
      add_le_add_left ((h t ht).trans h') _
    _ ≤ ν s + ε := by
      rw [add_assoc, ← Measure.add_apply]
      exact add_le_add_right hδ.le _

/-- Localize on the type variables without a separate exceptional set for each Borel set. -/
theorem Codes.localize (C : Codes X) (ρ : Measure X) [IsProbabilityMeasure ρ]
    (f g : X → ℝ≥0∞) (hf : Measurable f)
    (hfin : (∫⁻ x, f x ∂ρ) ≠ ∞) (gfin : (∫⁻ x, g x ∂ρ) ≠ ∞)
    (h : ∀ A ∈ C.sets, (∫⁻ x in A, f x ∂ρ) ≤ ∫⁻ x in A, g x ∂ρ) :
    f ≤ᵐ[ρ] g := by
  let := isFiniteMeasure_withDensity hfin
  let := isFiniteMeasure_withDensity gfin
  have hdom : ρ.withDensity f ≤ ρ.withDensity g := by
    refine C.dominate _ _ ?_
    intro s hs
    rw [withDensity_apply _ (C.meas hs), withDensity_apply _ (C.meas hs)]
    exact h s hs
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf
  intro s hs _
  simpa only [withDensity_apply _ hs] using (Measure.le_iff.mp hdom s hs)


/-! Finite weighted row pairs. The two directions of each off-diagonal edge
    have a single colour. Its value on the diagonal is immaterial. -/
structure Column (n : ℕ) where
  m : ℕ
  weight : Fin m → ℝ
  mass : ∑ y, weight y = 1
  nonneg : ∀ y, 0 ≤ weight y
  L : Fin n → Fin m → ℝ
  centred : ∀ i, ∑ y, weight y * L i y = 0
  scale : ℝ
  positive : 0 < scale

def Column.overlap {n : ℕ} (c : Column n) (keep : Finset (Fin c.m)) (i v : Fin n) :=
  (∑ y ∈ keep, c.weight y * c.L i y * c.L v y) / c.scale

structure Frame where
  n : ℕ
  p : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ p i
  prob : ∑ i, p i = 1
  columns : Bool → Column n
  regular : Bool → Fin n → Fin n → ℝ
  colour : Fin n → Fin n → Bool
  symm : ∀ i v, colour i v = colour v i

/-- A rectangle and its score after the prescribed deletions. In the regular
    tests the score is unmasked. Rectangles need not be disjoint. -/
structure Box (G : Frame) where
  left : Finset (Fin G.n)
  right : Finset (Fin G.n)
  score : Fin G.n → Fin G.n → ℝ

variable {G : Frame}

def Box.avg (b : Box G) (w : Fin G.n → Fin G.n → ℝ) : ℝ :=
  ∑ i ∈ b.left, ∑ v ∈ b.right, (G.p i * G.p v) * w i v

def Box.mass (b : Box G) := (∑ i ∈ b.left, G.p i) * (∑ v ∈ b.right, G.p v)

theorem Box.avg_one (b : Box G) : b.avg (fun _ _ => 1) = b.mass := by
  simp only [avg, mass, mul_one, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem Box.mass_nonneg (b : Box G) : 0 ≤ b.mass :=
  mul_nonneg (Finset.sum_nonneg (fun i _ => G.nonneg i))
    (Finset.sum_nonneg (fun i _ => G.nonneg i))

/-- None means the unconditional test. A specified colour always tests
    the same edge of G, regardless of the rectangle. -/
def payoff (q : Option Bool) (c : Bool) (x : ℝ) : ℝ :=
  if q = none ∨ q = some c then Real.exp x else 0

def Box.hit (b : Box G) (q : Option Bool) (F : ℝ) : ℝ :=
  b.avg (fun i v => min F (payoff q (G.colour i v) (b.score i v)))

def Box.linear (b : Box G) : ℝ := b.avg b.score

/-- A batch is the finite expansion of a test into labelled patterns.
    Each box already includes the type restrictions. -/
structure Batch (G : Frame) where
  size : ℕ
  box : Fin size → Box G

def Batch.total (b : Batch G) (f : Box G → ℝ) := ∑ i, f (b.box i)

/-- Addition of rectangle estimates. The correction has no colour factor. -/
theorem Batch.add_bounds (b : Batch G) (q : Option Bool) (F D L δ τ : ℝ)
    (hb : ∀ i, (b.box i).hit q F - L * (b.box i).linear ≤
      (D + δ) * (b.box i).mass + τ) :
    b.total (fun r => r.hit q F) - L * b.total Box.linear ≤
      (D + δ) * b.total Box.mass + b.size * τ := by
  simpa only [total, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)


/-! From the normalized finite deletion inequality to unnormalized rectangles.
    In this section b.score is the masked score S° of Section 33. -/
def Box.pivot (b : Box G) (j : Bool) (F : ℝ) (i v : Fin G.n) :=
  if i ≠ v ∧ G.colour i v = j then min 1 (Real.exp (b.score i v) / F) else 0

theorem Box.avg_mono (b : Box G) {f h : Fin G.n → Fin G.n → ℝ}
    (le : ∀ i v, f i v ≤ h i v) : b.avg f ≤ b.avg h :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (le i v) (mul_nonneg (G.nonneg i) (G.nonneg v))

theorem Box.avg_const (b : Box G) (r : ℝ) :
    b.avg (fun _ _ => r) = r * b.mass := by
  rw [← b.avg_one]
  simp only [avg, Finset.mul_sum, mul_one]
  simp only [mul_comm r]

theorem Box.avg_add (b : Box G) (f h : Fin G.n → Fin G.n → ℝ) :
    b.avg (fun i v => f i v + h i v) = b.avg f + b.avg h := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem Box.avg_scale (b : Box G) (r : ℝ) (f : Fin G.n → Fin G.n → ℝ) :
    b.avg (fun i v => r * f i v) = r * b.avg f := by
  simp only [avg, Finset.mul_sum, mul_left_comm r]

theorem Box.avg_sub (b : Box G) (f h : Fin G.n → Fin G.n → ℝ) :
    b.avg (fun i v => f i v - h i v) = b.avg f - b.avg h := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem Box.diag (b : Box G) {d : ℝ} (hd : 0 ≤ d) (hp : ∀ i, G.p i ≤ d) :
    b.avg (fun i v => if i = v then 1 else 0) ≤ d := by
  unfold avg
  simp only [mul_ite, mul_zero, mul_one, Finset.sum_ite_eq]
  calc
    _ ≤ ∑ i ∈ b.left, G.p i * d := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact mul_le_mul_of_nonneg_left (hp i) (G.nonneg i)
      · exact mul_nonneg (G.nonneg i) hd
    _ ≤ ∑ i, G.p i * d := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => mul_nonneg (G.nonneg i) hd)
    _ = d := by rw [← Finset.sum_mul, G.prob, one_mul]

theorem Box.cap_bound (b : Box G) (j : Bool) {F d : ℝ} (hF : 0 < F)
    (hd : 0 ≤ d) (hp : ∀ i, G.p i ≤ d) :
    b.hit (some j) F ≤ F * b.avg (b.pivot j F) + F * d := by
  have pt (i v : Fin G.n) :
      min F (payoff (some j) (G.colour i v) (b.score i v)) ≤
      F * b.pivot j F i v + F * (if i = v then 1 else 0) := by
    unfold pivot payoff
    by_cases hi : i = v
    · simp [hi]
    by_cases hc : G.colour i v = j
    · simp [hi, hc, mul_min_of_nonneg _ _ hF.le, mul_div_cancel₀ _ hF.ne']
    · simp [hi, hc, Ne.symm hc, min_eq_right hF.le]
  have e := b.avg_mono pt
  rw [b.avg_add, b.avg_scale, b.avg_scale] at e
  exact e.trans (add_le_add_right (mul_le_mul_of_nonneg_left (b.diag hd hp) hF.le) _)

/-- Only boxes with mass at least r need the graph estimate. The additive
    error is controlled explicitly even if some rows have mass zero. -/
theorem Box.from_deletion (b : Box G) (j : Bool) {F d r D δ R : ℝ}
    (hF : 0 < F) (hd : 0 ≤ d) (hp : ∀ i, G.p i ≤ d)
    (hr : 0 < r) (hR : 0 ≤ R) (hs : ∀ i v, -R ≤ b.score i v)
    (hD : 0 ≤ D) (he : 0 ≤ δ)
    (local_price : r ≤ b.mass →
      b.avg (fun i v => b.pivot j F i v - b.score i v) / b.mass ≤ D / F + δ) :
    b.hit (some j) F - F * b.linear ≤
      (D + F * δ) * b.mass + F * ((1 + R) * r + d) := by
  have bound : b.avg (b.pivot j F) - b.linear ≤
      (D / F + δ) * b.mass + (1 + R) * r := by
    unfold linear
    rw [← b.avg_sub]
    rcases le_total r b.mass with hb|hb
    · exact ((div_le_iff₀ (hr.trans_le hb)).mp (local_price hb)).trans
        (le_add_of_nonneg_right (by positivity))
    · have pt (i v : Fin G.n) : b.pivot j F i v - b.score i v ≤ 1 + R := by
        have p : b.pivot j F i v ≤ 1 := by
          unfold pivot
          split
          · exact min_le_left _ _
          · exact zero_le_one
        linarith [hs i v]
      have q := b.avg_mono pt
      rw [b.avg_const] at q
      exact (q.trans (mul_le_mul_of_nonneg_left hb (by positivity))).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) b.mass_nonneg))
  have e := mul_le_mul_of_nonneg_left bound hF.le
  rw [mul_add, ← mul_assoc, mul_add, mul_div_cancel₀ _ hF.ne'] at e
  linarith only [b.cap_bound j hF hd hp, e]


/-! The four graph scores used in the application. For a deleted test
    the two keep sets are fixed for the entire rectangle. -/
inductive Mode
| mixed (j : Bool) (r : ℝ)
| single (j : Bool) (r : ℝ)
| both
| deleted (j : Bool) (t : ℝ)

def Mode.which : Mode → Option Bool
  | .mixed j _ | .deleted j _ => some j
  | _ => none

def Mode.ordered : Mode → Bool
  | .deleted _ _ => true
  | _ => false

def Mode.coeff (m : Mode) (F : ℝ) := if m.ordered then F else 0

def Mode.eval (m : Mode) (X R : Bool → ℝ) : ℝ :=
  match m with
  | .mixed j r => X j + r * R (!j)
  | .single j r => r * R j
  | .both => X true + X false
  | .deleted j t => X j + t * X (!j)

def Frame.value (G : Frame) (m : Mode)
    (keep : ∀ j, Finset (Fin (G.columns j).m)) (i v : Fin G.n) :=
  m.eval (fun j => (G.columns j).overlap (keep j) i v) (fun j => G.regular j i v)

/-- Primitive inputs. Plain scores use the finite rectangle estimate of
    Section 26. Deleted scores need the conditional Section 33 bound only on
    boxes with sufficient mass. The diagonal may have either colour. -/
inductive Quote (b : Box G) (F D : ℝ) : Mode → ℝ → ℝ → Prop
| plain {m : Mode} {δ η : ℝ}
    (kind : m.ordered = false) (score : b.score = G.value m (fun _ => Finset.univ))
    (test : b.hit m.which F ≤ (D + δ) * b.mass + η) :
    Quote b F D m δ η
| deletion {j : Bool} {t d r R ε : ℝ}
    (keep : ∀ c, Finset (Fin (G.columns c).m))
    (score : b.score = G.value (.deleted j t) keep)
    (pos : 0 < F) (atom : 0 ≤ d) (small : ∀ i, G.p i ≤ d)
    (cut : 0 < r) (bd : 0 ≤ R) (scores : ∀ i v, -R ≤ b.score i v)
    (cost : 0 ≤ D) (slack : 0 ≤ ε)
    (test : r ≤ b.mass →
      b.avg (fun i v => b.pivot j F i v - b.score i v) / b.mass ≤ D / F + ε) :
    Quote b F D (.deleted j t) (F * ε) (F * ((1 + R) * r + d))

theorem Quote.bound {b : Box G} {m : Mode} {F D δ η : ℝ} (h : Quote b F D m δ η) :
    b.hit m.which F - m.coeff F * b.linear ≤ (D + δ) * b.mass + η := by
  cases h with
  | plain kind _ test => simpa only [Mode.coeff, kind, Bool.false_eq_true,
      ↓reduceIte, zero_mul, sub_zero] using test
  | deletion _ _ pos atom small cut bd scores cost slack test =>
    exact b.from_deletion _ pos atom small cut bd scores cost slack test

/-- Identity between the masked overlap and the original overlap minus the
    contribution of the deleted columns, including empty keep sets. -/
theorem Column.mask {n : ℕ} (c : Column n) (keep : Finset (Fin c.m)) (i v : Fin n) :
    c.overlap keep i v = c.overlap Finset.univ i v - c.overlap keepᶜ i v := by
  unfold overlap
  rw [eq_sub_iff_add_eq, ← add_div, Finset.sum_add_sum_compl]

/-- A finite approximation to three limiting moments. Different tests and
    type sets may use different subsequences of the SAME sequence of graphs.
    The third moment includes L = F in the ordered test and L = 0 otherwise. -/
structure Approx (graph : ℕ → Frame) (q : Mode) (F D a b z : ℝ) where
  idx : ℕ → ℕ
  cofinal : StrictMono idx
  data : ∀ n, Batch (graph (idx n))
  slack : ℕ → ℝ
  tiny : ℕ → ℝ
  local_bound : ∀ᶠ n in atTop, ∀ i,
    Quote ((data n).box i) F D q (slack n) (tiny n)
  small : Tendsto slack atTop (𝓝 0)
  rare : Tendsto (fun n => (data n).size * tiny n) atTop (𝓝 0)
  observed : Tendsto (fun n => (data n).total (fun r => r.hit q.which F)) atTop (𝓝 a)
  counts : Tendsto (fun n => (data n).total Box.mass) atTop (𝓝 b)
  correction : Tendsto (fun n => q.coeff F * (data n).total Box.linear) atTop (𝓝 z)

theorem Approx.bound {g : ℕ → Frame} {q : Mode} {F D a b z : ℝ}
    (w : Approx g q F D a b z) : a - z ≤ D * b := by
  have h := le_of_tendsto_of_tendsto (w.observed.sub w.correction)
    (((tendsto_const_nhds (x := D) |>.add w.small).mul w.counts).add w.rare)
    (w.local_bound.mono fun n hn => (w.data n).add_bounds q.which F D (q.coeff F) _ _ (fun i => (hn i).bound))
  simpa only [add_zero] using h


/-! One test on a finite window of marks. The underlying edge sample and
    its colour are shared between tests. A point of M encodes a whole
    ordered tuple, including the empty tuple at order zero. -/
variable {U Ω M : Type} [MeasurableSpace U] [MeasurableSpace Ω] [MeasurableSpace M]

structure Trial (Ω M : Type) [MeasurableSpace Ω] [MeasurableSpace M] where
  mode : Mode
  price : ℝ
  positive : 0 ≤ price
  raw : Ω → ℝ
  loss : M → ℝ
  rawMeas : Measurable raw
  lossMeas : Measurable loss

def Trial.ordered (t : Trial Ω M) := t.mode.ordered
def Trial.which (t : Trial Ω M) := t.mode.which

def Trial.reduced (t : Trial Ω M) (p : Ω × M) : ℝ := t.raw p.1 - t.loss p.2

theorem Trial.reducedMeas (t : Trial Ω M) : Measurable t.reduced :=
  (t.rawMeas.comp measurable_fst).sub (t.lossMeas.comp measurable_snd)

def Trial.correction (t : Trial Ω M) (F : ℝ) := if t.ordered then F else 0

/-- The signed term from the deletion bound involves NO edge indicator.
    The pushforward equality is the uncoloured insertion identity. -/
def Insert (t : Trial Ω M) (P : Measure Ω) (κ : Measure (Ω × M)) (B : Set M) : Prop :=
  let Q := κ.restrict (Prod.snd ⁻¹' B)
  (Q.map t.reduced = κ (Prod.snd ⁻¹' B) • P.map t.raw) ∧
    Integrable t.raw P ∧ (∫ ω, t.raw ω ∂P) = 0

theorem Insert.centred {t : Trial Ω M} {P : Measure Ω} {κ : Measure (Ω × M)} {B : Set M}
    (h : Insert t P κ B) : (∫ p in Prod.snd ⁻¹' B, t.reduced p ∂κ) = 0 := by
  obtain ⟨he,_,hz⟩ := h
  have e := congrArg (fun μ : Measure ℝ => ∫ x, x ∂μ) he
  rw [integral_map (f := fun x : ℝ => x) t.reducedMeas.aemeasurable measurable_id.aestronglyMeasurable,
    integral_smul_measure, integral_map (f := fun x : ℝ => x) t.rawMeas.aemeasurable measurable_id.aestronglyMeasurable,
    hz, smul_zero] at e
  exact e

def Trial.val (t : Trial Ω M) (χ : Ω → Bool) (p : Ω × M) : ℝ :=
  payoff t.which (χ p.1) (t.reduced p)

theorem Trial.meas (t : Trial Ω M) {χ : Ω → Bool} (hχ : Measurable χ) :
    Measurable (t.val χ) := by
  unfold val payoff
  refine Measurable.ite ?_ t.reducedMeas.exp measurable_const
  cases t.which with
  | none => simp
  | some j =>
    simpa using (measurableSet_eq_fun (measurable_const (a := j)) (hχ.comp
      (measurable_fst : Measurable (Prod.fst : Ω × M → Ω))))

def Trial.cut (t : Trial Ω M) (χ : Ω → Bool) (F : ℕ) (p : Ω × M) : ℝ≥0∞ :=
  ENNReal.ofReal (min ((F : ℝ) + 1) (t.val χ p))

theorem Trial.cut_meas (t : Trial Ω M) {χ : Ω → Bool} (hχ : Measurable χ) (n : ℕ) :
    Measurable (t.cut χ n) :=
  (measurable_const.min (t.meas hχ)).ennreal_ofReal

theorem Trial.uncap (t : Trial Ω M) {χ : Ω → Bool} (hχ : Measurable χ)
    (μ : Measure (Ω × M)) {a : ℝ≥0∞}
    (h : ∀ n, (∫⁻ p, t.cut χ n p ∂μ) ≤ a) :
    (∫⁻ p, ENNReal.ofReal (t.val χ p) ∂μ) ≤ a := by
  have hmono : Monotone (t.cut χ) := by
    intro i j hij p
    exact ENNReal.ofReal_mono (min_le_min (by exact_mod_cast
      (Nat.add_le_add_right hij 1) : (i : ℝ) + 1 ≤ (j : ℝ) + 1) le_rfl)
  have ev (p : Ω × M) : ENNReal.ofReal (t.val χ p) ≤ ⨆ n, t.cut χ n p := by
    obtain ⟨n,hn⟩ := exists_nat_gt (t.val χ p)
    apply le_iSup_of_le n
    unfold cut
    rw [min_eq_right (by linarith : t.val χ p ≤ (n : ℝ) + 1)]
  exact (lintegral_mono (g := fun p => ⨆ n, t.cut χ n p) ev).trans
    ((lintegral_iSup (t.cut_meas hχ) hmono).le.trans (iSup_le h))


/-! Conditional on the number m of points in a finite window, the points are
    iid. Selecting k ordered indices gives (m)_k possible choices, including
    repeated marks when distinct indices carry the same mark. -/
def poisson (rate : ℝ) (m : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal (Real.exp (-rate)) * ENNReal.ofReal rate ^ m) / (m.factorial : ℝ≥0∞)

theorem poisson_shift (rate : ℝ) (n k : ℕ) :
    poisson rate (n+k) * (n+k).descFactorial k =
      ENNReal.ofReal rate ^ k * poisson rate n := by
  have fac (j : ℕ) : (j.factorial : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos j).ne'
  have norm (j : ℕ) : poisson rate j * j.factorial =
      ENNReal.ofReal (Real.exp (-rate)) * ENNReal.ofReal rate ^ j :=
    ENNReal.div_mul_cancel (fac j) (ENNReal.natCast_ne_top _)
  have cancel {x y : ℝ≥0∞} (h : x * n.factorial = y * n.factorial) : x = y := by
    have hh := congrArg (fun a : ℝ≥0∞ => a / (n.factorial : ℝ≥0∞)) h
    simpa only [ENNReal.mul_div_cancel_right (fac n) (ENNReal.natCast_ne_top _)] using hh
  apply cancel
  have facid : (n.factorial : ℝ≥0∞) * (n+k).descFactorial k = (n+k).factorial := by
    rw [← Nat.cast_mul]
    exact congrArg Nat.cast (by simpa using Nat.factorial_mul_descFactorial (Nat.le_add_left k n))
  rw [mul_assoc, mul_comm ((n+k).descFactorial k : ℝ≥0∞), facid, norm,
    mul_assoc, norm, pow_add]
  ac_rfl

/-- The two disintegrations before cancelling factorials. 'rest n' is the
    score distribution with n independent window points and the outside
    randomness. The second marginal m is the product of k normalized
    mark laws. There is deliberately no hypothesis on the colour here. -/
structure Split (t : Trial Ω M) (P : Measure Ω) (κ : Measure (Ω × M)) where
  k : ℕ
  rate : ℝ
  nonneg : 0 ≤ rate
  m : Measure M
  rest : ℕ → Measure ℝ
  normalized : IsProbabilityMeasure m
  distributions : ∀ n, IsProbabilityMeasure (rest n)
  original : ∀ A, MeasurableSet A →
    P.map t.raw A = ∑' n, poisson rate n * rest n A
  selected : ∀ B, MeasurableSet B → ∀ A, MeasurableSet A →
    (κ.restrict (Prod.snd ⁻¹' B)).map t.reduced A =
    ∑' n, poisson rate (n+k) * (n+k).descFactorial k * (m B * rest n A)

variable {t₀ : Trial Ω M} {P₀ : Measure Ω} {ν : Measure (Ω × M)}

theorem Split.remove (s : Split t₀ P₀ ν) {B : Set M} (hB : MeasurableSet B) :
    (ν.restrict (Prod.snd ⁻¹' B)).map t₀.reduced =
      (ENNReal.ofReal s.rate ^ s.k * s.m B) • P₀.map t₀.raw := by
  apply Measure.ext
  intro A hA
  rw [s.selected B hB A hA, Measure.smul_apply, smul_eq_mul, s.original A hA,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [poisson_shift]
  ac_rfl

theorem Split.mass [IsProbabilityMeasure P₀] (s : Split t₀ P₀ ν)
    {B : Set M} (hB : MeasurableSet B) :
    ν (Prod.snd ⁻¹' B) = ENNReal.ofReal s.rate ^ s.k * s.m B := by
  have e := congrArg (fun μ : Measure ℝ => μ univ) (s.remove hB)
  simpa only [Measure.smul_apply, smul_eq_mul, Measure.map_apply t₀.rawMeas MeasurableSet.univ,
    Measure.map_apply t₀.reducedMeas MeasurableSet.univ, preimage_univ, Measure.restrict_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, measure_univ, mul_one] using e

theorem Split.insert [IsProbabilityMeasure P₀] (s : Split t₀ P₀ ν)
    {B : Set M} (hB : MeasurableSet B) (hi : Integrable t₀.raw P₀)
    (hz : (∫ ω, t₀.raw ω ∂P₀) = 0) : Insert t₀ P₀ ν B :=
  ⟨by rw [s.mass hB]; exact s.remove hB, hi, hz⟩


theorem Split.projection [IsProbabilityMeasure P₀] (s : Split t₀ P₀ ν) :
    ν.map Prod.snd = (ENNReal.ofReal s.rate ^ s.k) • s.m := by
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply measurable_snd hB, s.mass hB, Measure.smul_apply, smul_eq_mul]

/-- Enumerate the ordered marked tuples over the original outcome.
    The list keeps multiplicities, even if two tuples have equal marks. -/
def Tally (w : Ω → List M) (H : M → ℝ≥0∞) (ω : Ω) :=
  ∑ j : Fin (w ω).length, H ((w ω).get j)

def Attached (P : Measure Ω) (w : Ω → List M) (ν : Measure (Ω × M)) : Prop :=
  ∀ f : Ω × M → ℝ≥0∞, Measurable f →
  (∫⁻ p, f p ∂ν) = ∫⁻ ω, ∑ j : Fin (w ω).length, f (ω,(w ω).get j) ∂P

/-- The count disintegration and centring concern only the uncoloured law. -/
def Uncoloured (t : Trial Ω M) (P : Measure Ω) (ν : Measure (Ω × M)) : Prop :=
  Nonempty (Split t P ν) ∧ Integrable t.raw P ∧ (∫ ω, t.raw ω ∂P) = 0


/-! The finite-to-limit interface. There is no bound on the coloured
    limiting measure in these hypotheses. -/
def Trial.seen (t : Trial Ω M) (χ : Ω → Bool) (κ : U → Measure (Ω × M))
    (n : ℕ) (B : Set M) (u : U) : ℝ≥0∞ :=
  ∫⁻ p in Prod.snd ⁻¹' B, t.cut χ n p ∂κ u

def Trial.cost (t : Trial Ω M) (κ : U → Measure (Ω × M))
    (B : Set M) (u : U) : ℝ≥0∞ :=
  ENNReal.ofReal t.price * (κ u) (Prod.snd ⁻¹' B)

/-- Same graph sequence, type law, edge colour, and original edge law for all tests.
    The last field specifies convergence of three moments on the coding algebras. -/
structure CoreLink (g : ℕ → Frame) (C : Codes U) (H : Codes M)
    (ρ : Measure U) (P : U → Measure Ω) (χ : Ω → Bool)
    (t : Trial Ω M) (κ : U → Measure (Ω × M)) : Prop where
  finite : ∀ᵐ u ∂ρ, IsFiniteMeasure (κ u)
  measurable : ∀ n B, B ∈ H.sets → Measurable (t.seen χ κ n B)
  probability : ∀ᵐ u ∂ρ, IsProbabilityMeasure (P u)
  moments : ∀ (n : ℕ) A, A ∈ C.sets → ∀ B ∈ H.sets, ∃ a b : ℝ,
    ENNReal.ofReal a = (∫⁻ u in A, t.seen χ κ n B u ∂ρ) ∧
    ENNReal.ofReal b = (∫⁻ u in A, (κ u) (Prod.snd ⁻¹' B) ∂ρ) ∧
    Nonempty (Approx g t.mode (n + 1) t.price a b
      (∫ u in A, t.correction (n + 1) *
        (∫ p in Prod.snd ⁻¹' B, t.reduced p ∂κ u) ∂ρ))

structure Link (g : ℕ → Frame) (C : Codes U) (H : Codes M)
    (ρ : Measure U) (P : U → Measure Ω) (χ : Ω → Bool)
    (t : Trial Ω M) (κ : U → Measure (Ω × M)) : Prop
    extends CoreLink g C H ρ P χ t κ where
  selection : t.ordered = true → ∀ᵐ u ∂ρ, Uncoloured t (P u) (κ u)

variable {g : ℕ → Frame} {C : Codes U} {H : Codes M} {ρ : Measure U}
  {P : U → Measure Ω} {χ : Ω → Bool} {t : Trial Ω M} {κ : U → Measure (Ω × M)}

theorem Link.deletion (L : Link g C H ρ P χ t κ)
    (ho : t.ordered = true) (B : Set M) (hB : B ∈ H.sets) :
    ∀ᵐ u ∂ρ, Insert t (P u) (κ u) B := by
  refine (L.probability.and (L.selection ho)).mono ?_
  rintro u ⟨hp,⟨s⟩,hi,hz⟩
  exact s.insert (H.meas hB) hi hz

theorem Link.on_codes (L : Link g C H ρ P χ t κ)
    (n : ℕ) {A : Set U} (hA : A ∈ C.sets) {B : Set M} (hB : B ∈ H.sets) :
    (∫⁻ u in A, t.seen χ κ n B u ∂ρ) ≤ ∫⁻ u in A, t.cost κ B u ∂ρ := by
  obtain ⟨a,b,ha,hb,⟨w⟩⟩ := L.moments n A hA B hB
  have z : (∫ u in A, t.correction (n + 1) *
        (∫ p in Prod.snd ⁻¹' B, t.reduced p ∂κ u) ∂ρ) = 0 := by
    by_cases ho : t.ordered = true
    · apply integral_eq_zero_of_ae
      exact ae_restrict_of_ae ((L.deletion ho B hB).mono
        (fun u hu => by simp [hu.centred]))
    · simp [Trial.correction, ho]
  have h := w.bound
  rw [z, sub_zero] at h
  unfold Trial.cost
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ha, ← hb, ← ENNReal.ofReal_mul t.positive]
  exact ENNReal.ofReal_mono h

theorem Link.on_types [IsProbabilityMeasure ρ] (L : Link g C H ρ P χ t κ)
    (n : ℕ) {B : Set M} (hB : B ∈ H.sets) :
    t.seen χ κ n B ≤ᵐ[ρ] t.cost κ B := by
  obtain ⟨a,b,ha,hb,_⟩ := L.moments n univ C.all B hB
  rw [Measure.restrict_univ] at ha hb
  apply C.localize _ _ _ (L.measurable _ _ hB)
  · rw [← ha]
    exact ENNReal.ofReal_ne_top
  · unfold Trial.cost
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hb, ← ENNReal.ofReal_mul t.positive]
    exact ENNReal.ofReal_ne_top
  · exact fun _ hA => L.on_codes _ hA hB


/-- The coloured, weighted measure of the ordered marks. -/
def Trial.weighted (t : Trial Ω M) (χ : Ω → Bool) (ν : Measure (Ω × M)) : Measure M :=
  (ν.withDensity (fun p => ENNReal.ofReal (t.val χ p))).map Prod.snd

def Trial.due (t : Trial Ω M) (ν : Measure (Ω × M)) : Measure M :=
  ENNReal.ofReal t.price • ν.map Prod.snd

theorem Link.domination [IsProbabilityMeasure ρ] (L : Link g C H ρ P χ t κ)
    (hχ : Measurable χ) :
    ∀ᵐ u ∂ρ, t.weighted χ (κ u) ≤ t.due (κ u) := by
  let _ : Countable H.sets := H.count
  have sim : ∀ᵐ u ∂ρ, ∀ B : H.sets, ∀ n, t.seen χ κ n B.val u ≤ t.cost κ B.val u :=
    ae_all_iff.mpr fun B => ae_all_iff.mpr fun n => L.on_types n B.property
  refine (L.finite.and sim).mono ?_
  rintro u ⟨hfin,hu⟩
  have ht (B : Set M) (hB : B ∈ H.sets) :
      t.weighted χ (κ u) B ≤ t.due (κ u) B := by
    unfold Trial.weighted Trial.due
    rw [Measure.map_apply measurable_snd (H.meas hB),
      withDensity_apply _ ((H.meas hB).preimage measurable_snd),
      Measure.smul_apply, Measure.map_apply measurable_snd (H.meas hB)]
    exact t.uncap hχ _ (hu ⟨B,hB⟩)
  have fd : IsFiniteMeasure (t.due (κ u)) := by
    constructor
    rw [Trial.due, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have fw : IsFiniteMeasure (t.weighted χ (κ u)) :=
    ⟨(ht univ H.all).trans_lt (measure_lt_top _ _)⟩
  exact H.dominate _ _ ht

/-- Ordered price test with the full exponent. H can be any nonnegative
    measurable function of the marks and may be chosen after the fibre. -/
def Priced (t : Trial Ω M) (χ : Ω → Bool) (ν : Measure (Ω × M)) : Prop :=
  ∀ H : M → ℝ≥0∞, Measurable H →
    (∫⁻ p, ENNReal.ofReal (payoff t.which (χ p.1) (t.raw p.1)) * H p.2 ∂ν) ≤
      ENNReal.ofReal t.price *
        (∫⁻ m, ENNReal.ofReal (Real.exp (t.loss m)) * H m ∂ν.map Prod.snd)

theorem Trial.price_all (t : Trial Ω M) (hχ : Measurable χ)
    {ν : Measure (Ω × M)} (h : t.weighted χ ν ≤ t.due ν) : Priced t χ ν := by
  intro H hH
  let f (m : M) := ENNReal.ofReal (Real.exp (t.loss m)) * H m
  have hf : Measurable f := t.lossMeas.exp.ennreal_ofReal.mul hH
  have comp := lintegral_mono' h (le_refl f)
  unfold weighted due at comp
  rw [lintegral_map hf measurable_snd, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul ν (g := fun a => f a.2) (t.meas hχ).ennreal_ofReal (hf.comp measurable_snd),
    smul_eq_mul] at comp
  refine le_trans (le_of_eq ?_) comp
  apply lintegral_congr
  intro p
  change ENNReal.ofReal (payoff t.which (χ p.1) (t.raw p.1)) * H p.2 =
    ENNReal.ofReal (t.val χ p) * (ENNReal.ofReal (Real.exp (t.loss p.2)) * H p.2)
  unfold val reduced payoff
  split
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, sub_add_cancel]
  · simp


/-- The resulting inequality is integrated over P, the same probability
    measure for *every* tag. The right marginal is identified in Split.projection. -/
def PriceOn (t : Trial Ω M) (χ : Ω → Bool) (P : Measure Ω)
    (w : Ω → List M) (intensity : Measure M) : Prop :=
   ∀ H : M → ℝ≥0∞, Measurable H →
    (∫⁻ ω, ENNReal.ofReal (payoff t.which (χ ω) (t.raw ω)) * Tally w H ω ∂P) ≤
      ENNReal.ofReal t.price *
        (∫⁻ m, ENNReal.ofReal (Real.exp (t.loss m)) * H m ∂intensity)

theorem Priced.common {w : Ω → List M} (hp : Priced t χ ν) (hχ : Measurable χ)
    (ha : Attached P₀ w ν) : PriceOn t χ P₀ w (ν.map Prod.snd) := by
  intro H hH
  have he : Measurable (fun p : Ω × M =>
      ENNReal.ofReal (payoff t.which (χ p.1) (t.raw p.1)) * H p.2) := by
    let z : Trial Ω M := { t with loss := fun _ => 0, lossMeas := measurable_const }
    have h := (z.meas hχ).ennreal_ofReal.mul (hH.comp measurable_snd)
    simpa only [Trial.val, Trial.reduced, z, sub_zero, Function.comp_def] using! h
  have e := hp H hH
  rw [ha _ he] at e
  simpa only [Tally, Finset.mul_sum] using e

/-- For an unmarked test, take one dummy mark at every outcome. -/
theorem PriceOn.plain {p : Measure Ω} {τ : Measure M} [IsProbabilityMeasure τ]
    {m : M} (hp : PriceOn t χ p (fun _ => [m]) τ) (hl : ∀ y, t.loss y = 0) :
    (∫⁻ ω, ENNReal.ofReal (payoff t.which (χ ω) (t.raw ω)) ∂p) ≤
      ENNReal.ofReal t.price := by
  have h := hp (fun _ => 1) measurable_const
  simpa [Tally, hl, lintegral_const] using h


/-- Product tests on k marked points. The nullary product is included. -/
def productTest {k : ℕ} (h : Fin k → M → ℝ) (x : Fin k → M) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, h i (x i))

theorem PriceOn.ordered_bound {k : ℕ} {p : Measure Ω} {t : Trial Ω (Fin k → M)}
    {w : Ω → List (Fin k → M)} {Λ : Measure M} [SigmaFinite Λ]
    (hp : PriceOn t χ p w (Measure.pi fun _ : Fin k => Λ))
    (b : M → ℝ) (hl : ∀ x, t.loss x = ∑ i, b (x i))
    (h : Fin k → M → ℝ) (hm : ∀ i, Measurable (h i)) (hn : ∀ i x, 0 ≤ h i x)
    (hi : ∀ i, Integrable (fun x => Real.exp (b x) * h i x) Λ) :
    (∫⁻ ω, ENNReal.ofReal (payoff t.which (χ ω) (t.raw ω)) * Tally w (productTest h) ω ∂p)
      ≤ ENNReal.ofReal t.price *
        ENNReal.ofReal (∏ i, ∫ x, Real.exp (b x) * h i x ∂Λ) := by
  let f (i : Fin k) (x : M) := Real.exp (b x) * h i x
  have hfg : Integrable (fun x : Fin k → M => ∏ i, f i (x i))
      (Measure.pi fun _ : Fin k => Λ) :=
    Integrable.fintype_prod (μ := fun _ : Fin k => Λ) (f := f) hi
  have pos : 0 ≤ᵐ[Measure.pi (fun _ : Fin k => Λ)] (fun x : Fin k → M => ∏ i, f i (x i)) :=
    Eventually.of_forall fun x => Finset.prod_nonneg fun i _ =>
      mul_nonneg (Real.exp_nonneg _) (hn i _)
  have mt : Measurable (productTest h) :=
    (Finset.measurable_prod (f := fun i (x : Fin k → M) => h i (x i)) Finset.univ
      (fun i _ => (hm i).comp (measurable_pi_apply i))).ennreal_ofReal
  refine (hp (productTest h) mt).trans (le_of_eq ?_)
  have iden := integral_fin_nat_prod_eq_prod (E := fun _ : Fin k => M)
    (μ := fun _ => Λ) f
  change _ = ENNReal.ofReal t.price * ENNReal.ofReal (∏ i, ∫ x, f i x ∂Λ)
  rw [← iden, ofReal_integral_eq_lintegral_ofReal hfg pos]
  congr 1
  apply lintegral_congr
  intro x
  unfold f productTest
  rw [hl, Real.exp_sum, Finset.prod_mul_distrib,
    ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _))]


omit [MeasurableSpace Ω] [MeasurableSpace M] in
theorem Tally.sum (w : Ω → List M) (H : M → ℝ≥0∞) (ω : Ω) :
    Tally w H ω = ((w ω).map H).sum := by
  have h := congrArg (fun l => (l.map H).sum) (List.ofFn_get (w ω))
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_def, Tally] using h

/-- Exhaustion in (3.6). The list at a larger window adds tuples to the
    old list up to permutation. The infinite sum is the supremum of these
    tallies. Products at k = 0 have their usual value one. -/
theorem PriceOn.exhaust {k : ℕ} {p : Measure Ω} {t : Trial Ω (Fin k → M)}
    {w : ℕ → Ω → List (Fin k → M)} {Λ : Measure M} [SigmaFinite Λ]
    (W : ℕ → Set M)
    (hp : ∀ s, PriceOn t χ p (w s) (Measure.pi fun _ : Fin k => Λ.restrict (W s)))
    (grow : ∀ r s, r ≤ s → ∀ ω, ∃ l, (w s ω).Perm (w r ω ++ l))
    (hχ : Measurable χ) (b : M → ℝ) (hl : ∀ x, t.loss x = ∑ i, b (x i))
    (h : Fin k → M → ℝ) (hm : ∀ i, Measurable (h i)) (hn : ∀ i x, 0 ≤ h i x)
    (hi : ∀ i, Integrable (fun x => Real.exp (b x) * h i x) Λ)
    (hmw : ∀ s, Measurable (Tally (w s) (productTest h))) :
    (∫⁻ ω, ENNReal.ofReal (payoff t.which (χ ω) (t.raw ω)) *
      (⨆ s, Tally (w s) (productTest h) ω) ∂p) ≤
      ENNReal.ofReal t.price *
        ENNReal.ofReal (∏ i, ∫ x, Real.exp (b x) * h i x ∂Λ) := by
  let f (ω : Ω) := ENNReal.ofReal (payoff t.which (χ ω) (t.raw ω))
  have mf : Measurable f := by
    unfold f payoff
    apply Measurable.ennreal_ofReal
    refine Measurable.ite ?_ t.rawMeas.exp measurable_const
    cases t.which with
    | none => simp
    | some j => simpa using (measurableSet_eq_fun (measurable_const (a := j)) hχ)
  let q (s : ℕ) (ω : Ω) := f ω * Tally (w s) (productTest h) ω
  have mq : Monotone q := by
    intro r s hrs ω
    obtain ⟨a,ha⟩ := grow r s hrs ω
    unfold q
    apply mul_le_mul_right
    rw [Tally.sum, Tally.sum, (ha.map _).sum_eq, List.map_append, List.sum_append]
    exact le_add_of_nonneg_right (by simp)
  simp_rw [ENNReal.mul_iSup]
  change (∫⁻ ω, ⨆ s, q s ω ∂p) ≤ _
  rw [lintegral_iSup (fun s => show Measurable (q s) from mf.mul (hmw s)) mq]
  apply iSup_le
  intro s
  refine ((hp s).ordered_bound b hl h hm hn (fun i => (hi i).restrict)).trans ?_
  have pos (i : Fin k) (x : M) : 0 ≤ Real.exp (b x) * h i x :=
    mul_nonneg (Real.exp_nonneg _) (hn _ _)
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (pos i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (pos i))]
  exact mul_le_mul_right (Finset.prod_le_prod (fun i _ =>
    ENNReal.ofReal_mono (setIntegral_le_integral (hi i) (Eventually.of_forall (pos i))))) _


/-- Express the two positive semidefinite kernels by their Gram coordinates. -/
structure Factors (G : Frame) where
  d : ℕ
  e : ℕ
  a : Fin G.n → Fin d → ℝ
  b : Fin G.n → Fin e → ℝ

def Factors.pair (R : Factors G) : ℝ :=
  ∑ i, ∑ v, (G.p i * G.p v) *
    (∑ x, R.a i x * R.a v x) * (∑ y, R.b i y * R.b v y)

theorem Factors.sign (R : Factors G) : 0 ≤ R.pair := by
  have sq : R.pair = ∑ x, ∑ y, (∑ i, G.p i * R.a i x * R.b i y)^2 := by
    unfold pair
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      enter [2,i,2,v]
      rw [Finset.sum_comm]
    conv_lhs =>
      enter [2,i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_lhs =>
      enter [2,i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [sq]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _

/-- A full-measure conjunction meets the set of nonnegative covariances,
    even when the limiting integral is zero. -/
theorem select_type [IsProbabilityMeasure ρ] {z : U → ℝ} {good : U → Prop}
    (hz : Integrable z ρ) (hp : 0 ≤ ∫ u, z u ∂ρ) (hg : ∀ᵐ u ∂ρ, good u) :
    ∃ u, good u ∧ 0 ≤ z u := by
  by_contra hn
  have neg : ∀ᵐ u ∂ρ, z u < 0 := hg.mono (fun u hu => lt_of_not_ge (fun e => hn ⟨u,hu,e⟩))
  have nn : 0 ≤ᵐ[ρ] -z := neg.mono (fun u hu => neg_nonneg.mpr hu.le)
  have zero : ∫ u, (-z) u ∂ρ = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae nn)
    simp only [Pi.neg_apply, integral_neg]
    exact neg_nonpos.mpr hp
  have eq := (integral_eq_zero_iff_of_nonneg_ae nn hz.neg).mp zero
  obtain ⟨u,hu,eu⟩ := (neg.and eq).exists
  exact (neg_pos.mpr hu).ne' eu

/-- Conditional graph-to-law transfer. The tag set includes BOTH colours,
    all rational parameters, all orders and all finite windows. 'good' carries
    structural facts already established almost surely. -/
theorem simultaneous [IsProbabilityMeasure ρ] {I : Type} [Countable I] [Nonempty I]
    {Y : I → Type} [∀ i, MeasurableSpace (Y i)]
    (A : ∀ i, Codes (Y i)) (T : ∀ i, Trial Ω (Y i))
    (K : ∀ i, U → Measure (Ω × Y i)) (w : ∀ i, Ω → List (Y i)) (hχ : Measurable χ)
    (attach : ∀ i, ∀ᵐ u ∂ρ, Attached (P u) (w i) (K i u))
    (links : ∀ i, Link g C (A i) ρ P χ (T i) (K i))
    (R : ∀ n, Factors (g n)) {z : U → ℝ} (hz : Integrable z ρ)
    (pairing : Tendsto (fun n => (R n).pair) atTop (𝓝 (∫ u, z u ∂ρ)))
    {good : U → Prop} (hg : ∀ᵐ u ∂ρ, good u) :
    ∃ u, good u ∧ 0 ≤ z u ∧ IsProbabilityMeasure (P u) ∧
      ∀ i, PriceOn (T i) χ (P u) (w i) ((K i u).map Prod.snd) := by
  have pos := ge_of_tendsto pairing (Eventually.of_forall fun n => (R n).sign)
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have h : ∀ᵐ u ∂ρ, ∀ i, PriceOn (T i) χ (P u) (w i) ((K i u).map Prod.snd) :=
    ae_all_iff.mpr fun i =>
      (((links i).domination hχ).and (attach i)).mono fun u hu =>
        ((T i).price_all hχ hu.1).common hχ hu.2
  obtain ⟨u,⟨hu,ht⟩,hp⟩ := select_type hz pos (hg.and ((links i₀).probability.and h))
  exact ⟨u,hu,hp,ht⟩

/-! Specialization to the two-column law of Section 3. The entropy costs J
    and K are evaluated at the limiting column densities. 'combined' is the
    starting maximum bound for exp (X₁ + X₂). No price is optimized here. -/
abbrev Ratio := {r : ℚ // 0 ≤ r ∧ r < 1}

structure Model (Ω M : Type) [MeasurableSpace Ω] [MeasurableSpace M] where
  colour : Ω → Bool
  regular : Bool → Ω → ℝ
  residual : Bool → Ω → ℝ
  jump : Bool → M → ℝ
  colourMeas : Measurable colour
  regMeas : ∀ j, Measurable (regular j)
  resMeas : ∀ j, Measurable (residual j)
  jumpMeas : ∀ j, Measurable (jump j)
  D : Bool → ℝ
  nonneg : ∀ j, 0 ≤ D j
  μ : Bool → ℝ
  J : Bool → ℝ → ℝ
  K : Bool → ℝ → ℝ
  combined : ℝ
  combinedNonneg : 0 ≤ combined

namespace Model
variable (a : Model Ω M)

def totalScore (j : Bool) (ω : Ω) := a.regular j ω + a.residual j ω
def B (j : Bool) (r : ℝ) (y : M) := a.jump j y + r * a.jump (!j) y

def cost : Mode → ℝ
  | .mixed j r => a.D j * Real.exp (a.μ (!j) * a.K (!j) r)
  | .single j r => Real.exp (a.μ j * a.K j r)
  | .both => a.combined
  | .deleted j t => a.D j * Real.exp (a.μ (!j) * a.J (!j) t)

def score (m : Mode) (ω : Ω) := m.eval (fun j => a.totalScore j ω) (fun j => a.regular j ω)

theorem score_meas (m : Mode) : Measurable (a.score m) := by
  have hx (j : Bool) : Measurable (a.totalScore j) := (a.regMeas j).add (a.resMeas j)
  cases m with
  | mixed j r => exact (hx j).add (measurable_const.mul (a.regMeas (!j)))
  | single j r => exact measurable_const.mul (a.regMeas j)
  | both => exact (hx true).add (hx false)
  | deleted j t => exact (hx j).add (measurable_const.mul (hx (!j)))

theorem cost_nonneg (m : Mode) : 0 ≤ a.cost m := by
  cases m with
  | mixed j _ | deleted j _ => exact mul_nonneg (a.nonneg j) (Real.exp_nonneg _)
  | single _ _ => exact Real.exp_nonneg _
  | both => exact a.combinedNonneg

def plain (m : Mode) : Trial Ω Unit :=
  ⟨m, a.cost m, a.cost_nonneg m, a.score m, fun _ => 0, a.score_meas m, measurable_const⟩

def ordered (j : Bool) (r : ℝ) (k : ℕ) : Trial Ω (Fin k → M) :=
  let m := Mode.deleted j r
  ⟨m, a.cost m, a.cost_nonneg m, a.score m, fun x => ∑ i, a.B j r (x i),
    a.score_meas m, Finset.measurable_sum (f := fun i (x : Fin k → M) => a.B j r (x i))
      _ (fun i _ => ((a.jumpMeas j).add (measurable_const.mul
        (a.jumpMeas (!j)))).comp (measurable_pi_apply i))⟩

/-- Equations (3.7), (3.8) in exponential form, or the joint moment estimate. -/
def Ordinary (p : Measure Ω) (m : Mode) :=
  (∫⁻ ω, ENNReal.ofReal (payoff m.which (a.colour ω) (a.score m ω)) ∂p)
    ≤ ENNReal.ofReal (a.cost m)

abbrev Lists (Ω M : Type) := ∀ k : ℕ, ℕ → Ω → List (Fin k → M)

/-- Equation (3.6). For each order k the infinite tuple sum is exhausted by
    the lists in increasing windows. h need only be integrable after tilt. -/
def Ordered (p : Measure Ω) (Λ : Measure M) (w : Lists Ω M) (j : Bool) (r : ℝ) :=
  ∀ k : ℕ, ∀ h : Fin k → M → ℝ, (∀ i, Measurable (h i)) → (∀ i x, 0 ≤ h i x) →
    (∀ i, Integrable (fun x => Real.exp (a.B j r x) * h i x) Λ) →
    (∫⁻ ω, ENNReal.ofReal (payoff (some j) (a.colour ω) (a.totalScore j ω + r * a.totalScore (!j) ω)) *
      (⨆ s, Tally (w k s) (productTest h) ω) ∂p) ≤
    ENNReal.ofReal (a.D j * Real.exp (a.μ (!j) * a.J (!j) r)) *
       ENNReal.ofReal (∏ i, ∫ x, Real.exp (a.B j r x) * h i x ∂Λ)

def AllPrices (p : Measure Ω) (Λ : Measure M) (w : Lists Ω M) :=
  a.Ordinary p .both ∧ ∀ (j : Bool) (r : Ratio),
    a.Ordinary p (.mixed j r.val) ∧ a.Ordinary p (.single j r.val) ∧
    a.Ordered p Λ w j r.val

end Model


/-- The unmarked lift is just the original edge with a single empty tuple. -/
def trivialLift (p : Measure Ω) : Measure (Ω × Unit) :=
  p.map (fun ω => (ω, ()))

theorem trivial_attached (p : Measure Ω) : Attached p (fun _ => [()]) (trivialLift p) := by
  intro f hf
  unfold trivialLift
  rw [lintegral_map (g := fun ω => (ω,())) hf (measurable_id.prodMk measurable_const)]
  simp

variable {a : Model Ω M} {Λ : U → Measure M} {w : Model.Lists Ω M}

def BasicLink (g : ℕ → Frame) (C : Codes U) (ρ : Measure U) (P : U → Measure Ω)
    (a : Model Ω M) (m : Mode) : Prop :=
  ∃ A : Codes Unit, Link g C A ρ P a.colour (a.plain m) (fun u => trivialLift (P u))

theorem BasicLink.ae [IsProbabilityMeasure ρ] {m : Mode} (h : BasicLink g C ρ P a m) :
    ∀ᵐ u ∂ρ, a.Ordinary (P u) m := by
  obtain ⟨_,L⟩ := h
  refine (L.probability.and (L.domination a.colourMeas)).mono ?_
  rintro u ⟨hu,hp⟩
  have ht : IsProbabilityMeasure (trivialLift (P u)) :=
    (Measure.isProbabilityMeasure_map_iff (μ := P u) (f := fun ω => (ω,()))
      (measurable_id.prodMk measurable_const).aemeasurable).mpr hu
  have hm : IsProbabilityMeasure ((trivialLift (P u)).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr ht
  exact (((a.plain m).price_all a.colourMeas hp).common a.colourMeas
    (trivial_attached (P u))).plain (fun _ => rfl)

/-- In a window the normalized selected marks have product law. The field
    below records its normalization by the k-th power of the window mass.
    It does not assume the intensity of the actual tuple tally. -/
def WindowLink (g : ℕ → Frame) (C : Codes U) (ρ : Measure U) (P : U → Measure Ω)
    (a : Model Ω M) (Λ : U → Measure M) (w : Model.Lists Ω M) (W : ℕ → Set M)
    (j : Bool) (r : ℝ) (k s : ℕ) : Prop :=
  ∃ (A : Codes (Fin k → M)) (κ : U → Measure (Ω × (Fin k → M))),
    CoreLink g C A ρ P a.colour (a.ordered j r k) κ ∧
    ∀ᵐ u ∂ρ, Attached (P u) (w k s) (κ u) ∧
      Integrable (a.ordered j r k).raw (P u) ∧
      (∫ ω, (a.ordered j r k).raw ω ∂P u) = 0 ∧
      ∃ d : Split (a.ordered j r k) (P u) (κ u), d.k = k ∧
        ENNReal.ofReal d.rate ^ k • d.m =
         Measure.pi (fun _ : Fin k => (Λ u).restrict (W s))

variable {W : ℕ → Set M}

theorem WindowLink.ae [IsProbabilityMeasure ρ] {j : Bool} {r : ℝ} {k s : ℕ}
    (h : WindowLink g C ρ P a Λ w W j r k s) :
    ∀ᵐ u ∂ρ, PriceOn (a.ordered j r k) a.colour (P u) (w k s)
      (Measure.pi (fun _ : Fin k => (Λ u).restrict (W s))) := by
  obtain ⟨A,κ',core,hs⟩ := h
  have L : Link g C A ρ P a.colour (a.ordered j r k) κ' := by
    refine ⟨core, fun _ => hs.mono ?_⟩
    rintro u ⟨_,hi,hz,d,_,_⟩
    exact ⟨⟨d⟩,hi,hz⟩
  refine (L.probability.and ((L.domination a.colourMeas).and hs)).mono ?_
  rintro u ⟨hpu,hp,hat,_,_,d,hk,hd⟩
  have b := ((a.ordered j r k).price_all a.colourMeas hp).common a.colourMeas hat
  rw [d.projection, hk, hd] at b
  exact b


/-- The finite and probabilistic inputs to the two-column transfer.
    All data use the same subsequence, edge colour, type space and lists.
    Particular rectangle approximations may refine this subsequence. -/
structure Inputs (g : ℕ → Frame) (C : Codes U) (ρ : Measure U) (P : U → Measure Ω)
    (a : Model Ω M) (Λ : U → Measure M) (w : Model.Lists Ω M) (W : ℕ → Set M) : Prop where
  both : BasicLink g C ρ P a .both
  mixed : ∀ (j : Bool) (r : Ratio), BasicLink g C ρ P a (.mixed j r.val)
  single : ∀ (j : Bool) (r : Ratio), BasicLink g C ρ P a (.single j r.val)
  deleted : ∀ (j : Bool) (r : Ratio) k s, WindowLink g C ρ P a Λ w W j r.val k s
  growth : ∀ k r s, r ≤ s → ∀ ω, ∃ l, (w k s ω).Perm (w k r ω ++ l)
  tallies : ∀ k s, ∀ h : Fin k → M → ℝ, (∀ i, Measurable (h i)) →
    Measurable (Tally (w k s) (productTest h))

theorem Inputs.on_one_type [IsProbabilityMeasure ρ] [∀ u, SigmaFinite (Λ u)]
    (H : Inputs g C ρ P a Λ w W) :
    ∀ᵐ u ∂ρ, IsProbabilityMeasure (P u) ∧ a.AllPrices (P u) (Λ u) w := by
  obtain ⟨_,l⟩ := H.both
  refine l.probability.and (H.both.ae.and (ae_all_iff.mpr fun j =>
    ae_all_iff.mpr fun r => (H.mixed j r).ae.and ((H.single j r).ae.and ?_)))
  have countable_tests : ∀ᵐ u ∂ρ, ∀ k s, PriceOn (a.ordered j r.val k) a.colour (P u)
      (w k s) (Measure.pi (fun _ : Fin k => (Λ u).restrict (W s))) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun s => (H.deleted j r k s).ae
  refine countable_tests.mono ?_
  intro u hu k h hm hn hi
  exact PriceOn.exhaust W (hu k) (H.growth k) a.colourMeas (a.B j r.val)
    (fun _ => rfl) h hm hn hi (fun s => H.tallies k s h hm)

/-- Conditional graph-to-probability reduction. The predicate good is for
    additional structural properties proved almost surely, for example the
    Gaussian and quadratic representations. The limiting covariance need
    not be nonnegative at every pair of row types. -/
theorem graph_to_law [IsProbabilityMeasure ρ] [∀ u, SigmaFinite (Λ u)]
    (H : Inputs g C ρ P a Λ w W) (R : ∀ n, Factors (g n)) {z : U → ℝ}
    (hz : Integrable z ρ)
    (pairing : Tendsto (fun n => (R n).pair) atTop (𝓝 (∫ u, z u ∂ρ)))
    {good : U → Prop} (hg : ∀ᵐ u ∂ρ, good u) :
    ∃ u, good u ∧ 0 ≤ z u ∧ IsProbabilityMeasure (P u) ∧ a.AllPrices (P u) (Λ u) w := by
  have pos := ge_of_tendsto pairing (Eventually.of_forall fun n => (R n).sign)
  obtain ⟨u,⟨hu,ht⟩,hp⟩ := select_type hz pos (hg.and H.on_one_type)
  exact ⟨u,hu,hp,ht⟩

#print axioms Box.from_deletion
#print axioms Split.insert
#print axioms PriceOn.exhaust
#print axioms graph_to_law
end Ramsey
end

