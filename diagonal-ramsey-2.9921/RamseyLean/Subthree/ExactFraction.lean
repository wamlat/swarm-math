import Overlaps.LogCheck

/-! Exact nonnegative fractions for certificate checking. Avoid gcd
normalization during kernel reduction. Subtraction truncates at zero.
The division convention at zero agrees with that of the real numbers. -/
namespace Subthree.Numeric
open Real
open Overlaps.Cert (val S sPos val_nonneg val_pos)

structure Q where
  n : ℕ
  d : ℕ
  hd : 0 < d

def fix (x : ℕ) : Q := ⟨x,S,by decide⟩
def num (x : ℕ) : Q := ⟨x,1,by decide⟩

namespace Q

instance : One Q := ⟨num 1⟩
instance : Zero Q := ⟨num 0⟩
instance : Add Q := ⟨fun a b => ⟨a.n*b.d+b.n*a.d,a.d*b.d,Nat.mul_pos a.hd b.hd⟩⟩
instance : Sub Q := ⟨fun a b => ⟨a.n*b.d-b.n*a.d,a.d*b.d,Nat.mul_pos a.hd b.hd⟩⟩
instance : Mul Q := ⟨fun a b => ⟨a.n*b.n,a.d*b.d,Nat.mul_pos a.hd b.hd⟩⟩
instance : Div Q := ⟨fun a b => if h : 0 < b.n then
    ⟨a.n*b.d,a.d*b.n,Nat.mul_pos a.hd h⟩ else 0⟩

def le (a b : Q) := decide (a.n*b.d ≤ b.n*a.d)
def lt (a b : Q) := decide (a.n*b.d < b.n*a.d)
def eq (a b : Q) := decide (a.n*b.d = b.n*a.d)
def pos (a : Q) := decide (0 < a.n)
def floor (x : Q) := x.n*S/x.d
def ceil (x : Q) := x.floor+1
noncomputable def v (a : Q) : ℝ := (a.n:ℝ)/a.d

variable {a b : Q}

lemma dp (a : Q) : 0 < (a.d : ℝ) := by exact_mod_cast a.hd
lemma nn (a : Q) : 0 ≤ a.v := div_nonneg (Nat.cast_nonneg _) a.dp.le
lemma pos_ok (h : a.pos = true) : 0 < a.v :=
  div_pos (by exact_mod_cast (of_decide_eq_true h : 0 < a.n)) a.dp

lemma le_iff : a.le b = true ↔ a.v ≤ b.v := by
  rw [le, decide_eq_true_eq, v, v, div_le_div_iff₀ a.dp b.dp]
  norm_cast

lemma lt_iff : a.lt b = true ↔ a.v < b.v := by
  rw [lt, decide_eq_true_eq, v, v, div_lt_div_iff₀ a.dp b.dp]
  norm_cast

lemma eq_iff : a.eq b = true ↔ a.v = b.v := by
  rw [eq, decide_eq_true_eq, v, v, div_eq_div_iff a.dp.ne' b.dp.ne']
  norm_cast

@[simp]
lemma fix_v (n : ℕ) : (fix n).v = val n := rfl
@[simp]
lemma num_v (n : ℕ) : (num n).v = n := by simp [v,num]
@[simp]
lemma one : (1 : Q).v = 1 := by change (num 1).v = _; simp
@[simp]
lemma zero : (0 : Q).v = 0 := by change (num 0).v = _; simp
@[simp]
lemma mul (a b : Q) : (a*b).v = a.v*b.v := by
  change ((a.n*b.n:ℕ):ℝ)/(↑(a.d*b.d:ℕ)) = _
  rw [Nat.cast_mul,Nat.cast_mul,v,v,div_mul_div_comm]
@[simp]
lemma add (a b : Q) : (a+b).v = a.v+b.v := by
  change ((a.n*b.d+b.n*a.d:ℕ):ℝ)/(↑(a.d*b.d:ℕ)) = _
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,v,v,
    div_add_div _ _ a.dp.ne' b.dp.ne']
  ring

lemma sub (h : b.v ≤ a.v) : (a-b).v = a.v-b.v := by
  have hh := of_decide_eq_true (le_iff.mpr h) (p := b.n*a.d ≤ a.n*b.d)
  change ((a.n*b.d-b.n*a.d:ℕ):ℝ)/(↑(a.d*b.d:ℕ)) = _
  rw [Nat.cast_sub hh,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,v,v,
    div_sub_div _ _ a.dp.ne' b.dp.ne']
  ring

lemma sub_bound (a b : Q) : a.v-b.v ≤ (a-b).v := by
  rcases le_total b.v a.v with h|h
  · exact (sub h).ge
  · exact (sub_nonpos.mpr h).trans (nn _)

@[simp]
lemma div (a b : Q) : (a/b).v = a.v/b.v := by
  by_cases h : 0 < b.n
  · have he : a/b = ⟨a.n*b.d,a.d*b.n,Nat.mul_pos a.hd h⟩ := dite_eq_left h
    rw [he]
    simp only [v,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  · have he : a/b = 0 := dite_eq_right h
    rw [he,zero,v,v,show b.n=0 by omega]
    simp

lemma floor_ok (x : Q) : val x.floor ≤ x.v := by
  rw [val,v,div_le_div_iff₀ sPos x.dp]
  exact_mod_cast Nat.div_mul_le_self (x.n*S) x.d

lemma ceil_ok (x : Q) : x.v ≤ val x.ceil := by
  rw [val,v,div_le_div_iff₀ x.dp sPos]
  have h : x.n*S ≤ x.ceil*x.d := by
    rw [mul_comm x.ceil]
    exact (Nat.lt_mul_div_succ _ x.hd).le
  exact_mod_cast h

end Q
end Subthree.Numeric
