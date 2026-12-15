import Subthree.Exposure

/-! First and second shift identities for the new score. In a change
preserving the old support the new support penalty can only help. -/
noncomputable section
namespace Subthree.Scale.Maximal
open Overlaps Real Finset
open Overlaps.Cert (Arm Seed Feature allowed factor)
variable {V : Type} [Fintype V] [DecidableEq V] {s : Setting} {P : Plan s}
  {K : Scale P} {C : Colour V} {Y Z : Finset V} {a b : Seed V}
  (h : K.Maximal C Y Z a b) (hn : 0 < K.n)

include h in
lemma move (a' b' : Seed V) (h₁ : allowed Y K.r a') (h₂ : allowed Z K.b b')
    (ha : ∀ i, a.1.mass i = 0 → a'.1.mass i = 0)
    (hb : ∀ i, b.1.mass i = 0 → b'.1.mass i = 0) :
    K.total C Y Z a' b' ≤ K.total C Y Z a b * exp
      ((a'.1.penaltyLog K.r K.x - a.1.penaltyLog K.r K.x) +
       (b'.1.penaltyLog K.b K.y - b.1.penaltyLog K.b K.y)) := by
  have he := K.loss_le a' b' (S := support a) (T := support b)
    (fun i hi => ha i (carried a i hi)) (fun i hi => hb i (carried b i hi))
  apply le_of_mul_le_mul_right _ (exp_pos (-K.pen a' b'))
  apply (h.top a' b' h₁ h₂).trans
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  rw [exp_le_exp]
  unfold pen normCost
  linarith only [he]

def leftOther (K : Scale P) (C : Colour V) (Y Z : Finset V) (b : Seed V) (i : V) :=
  if i ∈ Y ∧ i ∈ Z then (K.blueF C).row K.n b i else 0

lemma red_stat : (h.armA hn).Stationary h.μ (leftOther K C Y Z b) K.n K.x
    (K.total C Y Z a b) := by
  let c := leftOther K C Y Z b
  have he (x : Seed V) (i : V) :
      c i * factor P.p (h.armA hn).H K.n x.1 x.2.val i = K.entry C Y Z x b i := by
    by_cases hi : i ∈ Y ∧ i ∈ Z
    · simp only [entry,c,leftOther,hi]
      exact mul_comm _ _
    · simp [entry,c,leftOther,hi]
  constructor
  · intro i
    unfold leftOther
    split
    · exact Feature.row_nn _ _ _ _
    · exact le_rfl
  · intro i; exact (h.mass i).trans (he a i).symm
  · intro ν' hs β hβ
    let x : Seed V := (ν',⟨β,hβ⟩)
    have ha : allowed Y K.r x := fun hr i hi => hs i (h.left hr i hi)
    have ht := h.move x b ha h.right hs (fun _ he => he)
    rw [sub_self, add_zero] at ht
    exact (sum_congr rfl (fun i _ => he x i)).trans_le ht

def rightOther (K : Scale P) (C : Colour V) (Y Z : Finset V) (a : Seed V) (i : V) :=
  if i ∈ Y ∧ i ∈ Z then (K.redF C).row K.n a i else 0

lemma blue_stat : (h.armB hn).Stationary h.μ (rightOther K C Y Z a) K.n K.y
    (K.total C Y Z a b) := by
  let c := rightOther K C Y Z a
  have he (x : Seed V) (i : V) :
      c i * factor P.z (h.armB hn).H K.n x.1 x.2.val i = K.entry C Y Z a x i := by
    by_cases hi : i ∈ Y ∧ i ∈ Z
    · simp only [entry,c,rightOther,hi]
      rfl
    · simp [entry,c,rightOther,hi]
  constructor
  · intro i
    unfold rightOther
    split
    · exact Feature.row_nn _ _ _ _
    · exact le_rfl
  · intro i; exact (h.mass i).trans (he b i).symm
  · intro ν' hs β hβ
    let x : Seed V := (ν',⟨β,hβ⟩)
    have hb : allowed Z K.b x := fun hr i hi => hs i (h.right hr i hi)
    have ht := h.move a x h.left hb (fun _ he => he) hs
    rw [sub_self, zero_add] at ht
    exact (sum_congr rfl (fun i _ => he x i)).trans_le ht


omit [DecidableEq V] in
lemma shift {p r ξ T : ℝ} {A : Arm V p r} {μ : Weights V} {c : V → ℝ} {n : ℕ}
    (hm : A.Stationary μ c n ξ T) (ht : 0 < T) (hn' : 1 < n) :
    μ.mean A.ratio = 1 ∧ μ.mean (fun i => (A.ratio i-1)^2) ≤ 2/((n:ℝ)-1) := by
  apply μ.maximal_shift c A.Δ hn' A.bp A.bl ht hm.nonneg hm.mass
  intro β hβ
  have hu := hm.move A.ν (fun _ he => he) β hβ
  rw [sub_self, Real.exp_zero, mul_one] at hu
  simpa only [Arm.Δ,Weights.excess,sub_add_cancel] using
    (show (∑ i, c i * (β * max (A.ν.mean (A.H i)-p-β) 0)^n) ≤ T from hu)

def good (h : K.Maximal C Y Z a b) (t : ℝ) (i : V) : Prop :=
  0 < h.μ.mass i ∧ |(h.armA (Nat.zero_lt_of_lt K.hn)).ratio i-1| ≤ t ∧
    |(h.armB (Nat.zero_lt_of_lt K.hn)).ratio i-1| ≤ t

instance decGood (h : K.Maximal C Y Z a b) (t : ℝ) : DecidablePred (h.good t) :=
  fun i => by unfold good; infer_instance

theorem retained {t : ℝ} (ht : 0 < t) :
    1 - 4 / ((K.n:ℝ)-1) / t^2 ≤ h.μ.kept (h.good t) := by
  have nn := Nat.zero_lt_of_lt K.hn
  let f := (h.armA nn).ratio
  let g := (h.armB nn).ratio
  have ha := (h.μ.lost_variance f ht).trans
    (div_le_div_of_nonneg_right (shift (h.red_stat nn) h.pos K.hn).2 (sq_nonneg _))
  have hb := (h.μ.lost_variance g ht).trans
    (div_le_div_of_nonneg_right (shift (h.blue_stat nn) h.pos K.hn).2 (sq_nonneg _))
  have h₁ := h.μ.lost_union (fun i => 0 < h.μ.mass i)
    (fun i => |f i-1| ≤ t ∧ |g i-1| ≤ t)
  rw [h.μ.positive_lost,zero_add] at h₁
  have h₂ := h.μ.lost_union (fun i => |f i-1| ≤ t) (fun i => |g i-1| ≤ t)
  apply sub_le_sub_left
  exact (h₁.trans h₂).trans ((add_le_add ha hb).trans_eq (by ring))

end Subthree.Scale.Maximal
