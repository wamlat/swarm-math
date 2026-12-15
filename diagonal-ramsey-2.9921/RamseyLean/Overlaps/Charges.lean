module

public import Overlaps.LogCheck
public import Overlaps.Cost

/-! Soundness of the integer cost witnesses used by the degree table. -/

@[expose] public section
namespace Overlaps.Cert
open Real Cost

def V (p t : ℕ) := p*S + (S-p)*t

structure JBound where
  full : ℕ
  top : ℕ
  bot : ℕ
  part : ℕ

def JBound.ok (j : JBound) (p t : ℕ) :=
  upper S p j.full && upper (V p t) (p*S) j.top && lower S (S-t) j.bot &&
  decide (V p t * j.top ≤ S^2 * j.part + (S^2 - V p t) * j.bot)

lemma V_real {p t : ℕ} (hp : p ≤ S) :
    success (val p) (val t) = (V p t:ℝ)/(S:ℝ)^2 := by
  have hs := sPos
  unfold success val V
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp]
  field_simp

lemma JBound.sound {j : JBound} {p t : ℕ} (hp : 0 < p) (hp' : p < S)
    (ht : 0 < t) (ht' : t < S) (hj : j.ok p t = true) :
    entropy (val p) 1 ≤ val j.full ∧ entropy (val p) (val t) ≤ val j.part := by
  simp only [ok, Bool.and_eq_true] at hj
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hj
  have hs : 0 < S := by decide
  have vs := sPos
  have hv : 0 < V p t := by unfold V; positivity
  have hv' : V p t ≤ S^2 := by
    unfold V
    apply le_trans (add_le_add_right (Nat.mul_le_mul_left (S-p) ht'.le) _)
    rw [← add_mul, Nat.add_sub_of_le hp'.le, sq]
  constructor
  · rw [entropy_one (val_pos hp), ← Real.log_inv, val, inv_div]
    exact upper_ok hs hp h1
  have he : success (val p) (val t)/val p = (V p t:ℝ)/((p*S:ℕ):ℝ) := by
    rw [V_real hp'.le, Nat.cast_mul]
    unfold val
    field_simp
  have he' : log (1-val t) = -log ((S:ℝ)/((S-t:ℕ):ℝ)) := by
    rw [← Real.log_inv,inv_div,← show val S = 1 from val_S, ← val_sub ht'.le]
    rfl
  rw [entropy_eq (val_pos hp),he,he']
  have ha := upper_ok hv (Nat.mul_pos hp hs) h2
  have hb := lower_ok hs (Nat.sub_pos_of_lt ht') h3
  have hc : success (val p) (val t) ≤ 1 := by
    rw [V_real hp'.le, div_le_one (by positivity)]
    exact_mod_cast hv'
  have hd : 0 ≤ success (val p) (val t) := by rw [V_real hp'.le]; positivity
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left ha hd)
    (mul_le_mul_of_nonneg_left (neg_le_neg hb) (sub_nonneg.mpr hc)))
  have hx : (V p t:ℝ) * j.top ≤ (S:ℝ)^2 * j.part + ((S^2-V p t:ℕ):ℝ)*j.bot := by
    exact_mod_cast of_decide_eq_true h4
  rw [Nat.cast_sub hv', Nat.cast_pow] at hx
  rw [V_real hp'.le]
  unfold val
  field_simp
  linarith only [hx]

structure Fee where
  logCap : ℕ
  cap : ℕ

def Fee.ok (f : Fee) (k r extra : ℕ) :=
  upper (S^3) (k*r) f.logCap &&
    decide (k + (extra+f.logCap)*S ≤ S^2 + f.cap*S)

noncomputable def actual (k : ℕ) := (k:ℝ)/(S:ℝ)^2

lemma Fee.sound {f : Fee} {k r extra : ℕ} {x : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hx : psi x ≤ psi (actual k) + val extra) (hf : f.ok k r extra = true) :
    psi x - log (val r) ≤ val f.cap := by
  obtain ⟨hu,hf'⟩ := Bool.and_eq_true _ _ |>.mp hf
  have hs : 0 < S := by decide
  have vs := sPos
  have h := upper_ok (pow_pos hs 3) (Nat.mul_pos hk hr) hu
  have h1 : 0 < actual k := by unfold actual; positivity
  have h2 := val_pos hr
  have e : ((S^3:ℕ):ℝ)/((k*r:ℕ):ℝ) = (actual k * val r)⁻¹ := by
    rw [Nat.cast_pow, Nat.cast_mul]
    unfold actual val
    field_simp
  rw [e,Real.log_inv,Real.log_mul h1.ne' h2.ne'] at h
  have hm : (k:ℝ) + ((extra:ℝ)+f.logCap)*S ≤ (S:ℝ)^2 + (f.cap:ℝ)*S := by
    exact_mod_cast of_decide_eq_true hf'
  have hc : actual k + (val extra+val f.logCap) ≤ 1 + val f.cap := by
    unfold actual val
    field_simp
    linarith only [hm]
  unfold psi at hx
  unfold psi
  linarith only [h,hx,hc]

inductive Mode where
  | solo (t h : ℕ)
  | pair

namespace Mode
def tilt : Mode → ℕ
  | solo t _ => t
  | pair => 280000000000

def left : Mode → ℕ
  | solo _ h => h*S
  | pair => S^2

def right : Mode → ℕ
  | solo t h => t*h
  | pair => S^2

def extra : Mode → ℕ
  | solo _ _ => 0
  | pair => 198154460140

def valid : Mode → ℕ → Bool
  | solo t h, u => decide (0 < t ∧ t < S ∧ 0 < h ∧ u = 0)
  | pair, u => decide (0 < u)

lemma sound {m : Mode} {u : ℕ} (h : m.valid u = true) :
    0 < m.tilt ∧ m.tilt < S ∧ 0 < m.left ∧ 0 < m.right ∧
    ∃ q : Profile, q.tilt = val m.tilt ∧ (∀ y : ℝ, u = 0 → y = 0 → y ∈ q.second) ∧
      (0 < u → ∀ y, y ∈ q.second) ∧
      psi q.height ≤ psi (actual m.left) + val m.extra ∧
      psi (q.tilt*q.height) ≤ psi (actual m.right) + val m.extra := by
  have hs : 0 < S := by decide
  have vs := sPos
  cases m with
  | solo t a =>
    obtain ⟨ht,ht',ha,rfl⟩ := of_decide_eq_true h
    refine ⟨ht,ht',Nat.mul_pos ha hs,Nat.mul_pos ht ha,
      single _ _ (val_pos ha) (val_pos ht),rfl,?_,?_,?_,?_⟩
    · intro y _ hy; exact hy
    · intro hu; contradiction
    · have e : actual (a*S) = val a := by unfold actual val; rw [Nat.cast_mul]; field_simp
      simp only [single,left,extra,e,val_zero,add_zero,le_refl]
    · have e : actual (t*a) = val t * val a := by unfold actual val; rw [Nat.cast_mul]; field_simp
      simp only [single,right,extra,e,val_zero,add_zero,le_refl]
  | pair =>
    have u' : 0 < u := of_decide_eq_true h
    have e : psi (actual (S^2)) = 0 := by
      rw [actual,Nat.cast_pow,div_self (by positivity)]
      simp [psi]
    refine ⟨by decide,by decide,by decide,by decide,two,?_,fun _ _ _ => Set.mem_univ _,
      fun _ _ => Set.mem_univ _,?_,?_⟩
    · norm_num [two,Param.t,val,S,tilt]
    · simpa only [two,left,e,zero_add,extra] using common_fee
    · simpa only [two,right,e,zero_add,extra,Param.psi_eq] using common_fee

end Mode
end Overlaps.Cert
