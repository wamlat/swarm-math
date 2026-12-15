module

public import Overlaps.Sample

/-! A finite obstruction to simultaneous maximality in both colours. -/

@[expose] public section
noncomputable section
namespace Overlaps.Cert
open Real Filter
variable {V : Type} [Fintype V] [DecidableEq V] {s : Setting} {P : Plan s}

namespace Calibration
variable (K : Calibration P)

def gainR (A : Arm V P.p K.r) (B : Arm V P.z K.b) (n : ℕ) (i v : V) :=
  A.gain n 1 i v * B.gain n s.q.tilt i v

def gainB (A : Arm V P.p K.r) (B : Arm V P.z K.b) (n : ℕ) (i v : V) :=
  A.gain n s.q.tilt i v * B.gain n 1 i v

structure Blocked (μ : Weights V) (red : V → V → Prop) [DecidableRel red]
    (A : Arm V P.p K.r) (B : Arm V P.z K.b) (n : ℕ) : Prop where
  left : A.Regular μ n K.ξ
  right : B.Regular μ n K.ξ
  redSide : ∀ v, 0 < μ.mass v → μ.redSum red (K.gainR A B n) v ≤
    exp (A.charge K.ξ 1 v + B.charge K.ξ s.q.tilt v - P.a/s.w)
  blueSide : ∀ v, 0 < μ.mass v → μ.blueSum red (K.gainB A B n) v ≤
    exp (A.charge K.ξ s.q.tilt v + B.charge K.ξ 1 v - P.c/s.w)

variable {K} {μ : Weights V} {red : V → V → Prop} [DecidableRel red]
  {A : Arm V P.p K.r} {B : Arm V P.z K.b} {n : ℕ}

lemma Blocked.sum (H : K.Blocked μ red A B n) {G : V → Prop} [DecidablePred G]
    (h : 0 < μ.kept G) (v : Subtype G) (hv : 0 < μ.mass v.val)
    (hta : A.Typical K.ξ K.τ v.val) (htb : B.Typical K.ξ K.τ v.val) :
    let ν₁ := μ.restrict G h
    let R := fun i j : Subtype G => red i.val j.val
    μ.kept G * (ν₁.redSum R (fun i j => exp (psi s.q.height) * K.gainR A B n i.val j.val) v +
      ν₁.blueSum R (fun i j => exp (psi (s.q.tilt*s.q.height)) * K.gainB A B n i.val j.val) v)
      ≤ K.redLimit + K.blueLimit := by
  intro ν R
  have ha := H.left.active _ hv
  have hb := H.right.active _ hv
  have h1 := A.cost_le K.red1 ha hta
  have h2 := A.cost_le K.redt ha hta
  have h3 := B.cost_le K.blue1 hb htb
  have h4 := B.cost_le K.bluet hb htb
  rw [mul_add]
  apply add_le_add
  · let f := fun i => if i ≠ v.val ∧ red i v.val then K.gainR A B n i v.val else 0
    have hf : ∀ i, 0 ≤ f i := by
      intro i; unfold f; split
      · exact mul_nonneg (A.gain_nonneg _ _ _ _) (B.gain_nonneg _ _ _ _)
      · exact le_rfl
    have hz := (μ.restrict_mean G h f hf).trans (H.redSide v.val hv)
    have he : ∀ i : Subtype G,
        (if i ≠ v ∧ R i v then exp (psi s.q.height) * K.gainR A B n i.val v.val else 0)
        = exp (psi s.q.height) * f i.val := by
      intro i; simp [R,f,Subtype.ext_iff,mul_ite]
    unfold Weights.redSum
    simp_rw [he]
    rw [Weights.mean_scale, mul_left_comm, redLimit,exp_add]
    exact mul_le_mul_of_nonneg_left (hz.trans
      (exp_le_exp.mpr (by linarith only [h1,h4]))) (exp_pos _).le
  · let f := fun i => if i ≠ v.val ∧ ¬red i v.val then K.gainB A B n i v.val else 0
    have hf : ∀ i, 0 ≤ f i := by
      intro i; unfold f; split
      · exact mul_nonneg (A.gain_nonneg _ _ _ _) (B.gain_nonneg _ _ _ _)
      · exact le_rfl
    have hz := (μ.restrict_mean G h f hf).trans (H.blueSide v.val hv)
    have he : ∀ i : Subtype G,
        (if i ≠ v ∧ ¬R i v then exp (psi (s.q.tilt*s.q.height)) * K.gainB A B n i.val v.val else 0)
        = exp (psi (s.q.tilt*s.q.height)) * f i.val := by
      intro i; simp [R,f,Subtype.ext_iff,mul_ite]
    unfold Weights.blueSum
    simp_rw [he]
    rw [Weights.mean_scale, mul_left_comm, blueLimit,exp_add]
    exact mul_le_mul_of_nonneg_left (hz.trans
      (exp_le_exp.mpr (by linarith only [h2,h3]))) (exp_pos _).le

lemma eventual_L (b : ℝ) : ∀ᶠ m : ℕ in atTop, b ≤ (L m:ℝ) :=
  (cast_L_limit tendsto_id).eventually (eventually_ge_atTop b)

lemma eventual_ratio (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ∀ᶠ m : ℕ in atTop, x / (L m:ℝ) ≤ y := by
  filter_upwards [eventual_L (x/y)] with m hm
  rw [div_le_iff₀ (L_pos _),mul_comm]
  exact (div_le_iff₀ hy).mp hm

/-- Fix these constants before considering any graph. With sufficiently
small atoms, the simultaneous bounds on red and blue extensions are impossible. -/
structure Scale (K : Calibration P) where
  n : ℕ
  hn : 1 < n
  nR : 2*K.r*(1+K.ξ) ≤ n
  nB : 2*K.b*(1+K.ξ) ≤ n
  δ : ℝ
  hδ : 0 < δ
  obstruction : ∀ {V : Type} [Fintype V] [DecidableEq V] (μ : Weights V)
    (red : V → V → Prop) [DecidableRel red] (A : Arm V P.p K.r) (B : Arm V P.z K.b),
    K.Blocked μ red A B n → (∀ i, μ.mass i ≤ δ) → False

set_option maxHeartbeats 1200000 in
theorem scale_exists (K : Calibration P) : Nonempty (Scale K) := by
  let C := 2*unitBound P.p K.r K.ξ + 2*unitBound P.z K.b K.ξ
  have hC : 0 ≤ C := by unfold C unitBound; positivity
  let η := 1 - (K.redLimit + K.blueLimit)
  have hη : 0 < η := sub_pos.mpr K.gap
  have hη' : η ≤ 1 := sub_le_self _ (add_nonneg (exp_pos _).le (exp_pos _).le)
  obtain ⟨N,κ,hκ,H⟩ := extension_exists s.q hC hη hη'
  let k := min κ (1/2)
  have hk : 0 < k := lt_min hκ (by norm_num)
  have hk' : k ≤ 1/2 := min_le_right _ _
  have hle : k ≤ κ := min_le_left _ _
  have ht := K.τp
  have hev : ∀ᶠ m : ℕ in atTop,
      1 < L m ∧ 2/((L m:ℝ)-1)/(k/3)^2 ≤ k/2 := by
    have h0 : 0 < k/2*(k/3)^2 := by positivity
    filter_upwards [eventual_L (2/(k/2*(k/3)^2)+1),eventually_ge_atTop 1] with m hn hm
    have hn' : 1 < L m := by unfold L; omega
    have hp : (1:ℝ) < (L m:ℝ) := by exact_mod_cast hn'
    refine ⟨hn',?_⟩
    rw [div_le_iff₀ (by positivity : 0 < (k/3)^2),div_le_iff₀ (by linarith : 0 < (L m:ℝ)-1),
      mul_comm, ← div_le_iff₀ h0]
    linarith only [hn]
  have hτ : 0 < (K.τ*k/6)^4 := by positivity
  obtain ⟨m,hm,⟨hn,hv⟩,hR,hB,h1,h2⟩ := ((eventually_ge_atTop N).and
    (hev.and ((eventual_L (2*K.r*(1+K.ξ))).and ((eventual_L (2*K.b*(1+K.ξ))).and
      ((eventual_ratio (24*unitBound P.p K.r K.ξ) hτ).and
        (eventual_ratio (24*unitBound P.z K.b K.ξ) hτ)))))).exists
  refine ⟨⟨L m, hn, hR, hB, k/2, by positivity, ?_⟩⟩
  intro V inst eq μ red dec A B h hatom
  obtain ⟨G,dG,hg,ha,hb⟩ := good_mass h.left h.right hk hk' hv
  have hg' : 0 < μ.kept G := by linarith only [ha.mass]
  let ν := μ.restrict G hg'
  let R := fun i v : Subtype G => red i.val v.val
  let T := fun v : Subtype G => A.Typical K.ξ K.τ v.val ∧ B.Typical K.ξ K.τ v.val
  have ht' : ν.lost T ≤ κ := by
    have ta := ha.typical hg' (by omega) hk ht h1
    have tb := hb.typical hg' (by omega) hk ht h2
    apply le_trans (ν.lost_union (fun i => A.Typical K.ξ K.τ i.val)
      (fun i => B.Typical K.ξ K.τ i.val))
    exact (add_le_add ta tb).trans (by linarith)
  have hmom : ν.avg (fun i v => D m (A.d i.val v.val * A.X (L m) i.val v.val) +
      D m (B.d i.val v.val * B.X (L m) i.val v.val)) ≤ C := by
    rw [Weights.avg_add]
    exact add_le_add (ha.moment hg') (hb.moment hg')
  have hi : ∀ i, ν.mass i ≤ κ := by
    intro i
    apply le_trans _ hle
    change μ.mass i.val / μ.kept G ≤ k
    rw [div_le_iff₀ hg']
    linarith only [hatom i.val, mul_le_mul_of_nonneg_left ha.mass hk.le]
  obtain ⟨v,⟨hta,htb⟩,hgain⟩ := H m hm ν
    (fun i v => A.X (L m) i.val v.val) (fun i v => B.X (L m) i.val v.val)
    (fun i v => A.d i.val v.val) (fun i v => B.d i.val v.val) R T (μ.kept G)
    (A.gram G _) (B.gram G _) (fun i v => s.second _ fun hu =>
      B.inactive_X (K.bzero.mpr hu) _ _ _)
    (fun i v => (ha.multiplier i v).trans hle) (fun i v => (hb.multiplier i v).trans hle)
    hmom hi ht' (by linarith only [hg,hle])
  have hsum := h.sum hg' v (ha.pos _ v.property) hta htb
  dsimp only at hsum
  rw [show 1 - η = K.redLimit + K.blueLimit by unfold η;ring] at hgain
  simp only [Profile.red,Profile.blue,gainR,gainB,Arm.gain,one_mul,mul_assoc] at hsum hgain
  exact (not_lt_of_ge hsum) hgain

end Calibration
end Overlaps.Cert
