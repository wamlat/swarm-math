import Subthree.PrimitiveBlocks

/-! Pure tensors with a common ambient coordinate space. The entries
factor slot by slot and so do scalar products. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
namespace Tensor

variable {A B C D I : Type}

def word [Fintype A] (x : A → Vec I) : Vec (A → I) :=
  vec fun f => ∏ a, x a (f a) ()

variable [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [Fintype I]

lemma word_inner (x y : A → Vec I) :
    ⟪word x,word y⟫ = ∏ a, ⟪x a,y a⟫ := by
  simp only [entries,word,vec,Matrix.of_apply, Fintype.prod_sum,prod_mul_distrib]

lemma word_norm (x : A → Vec I) : ‖word x‖ = ∏ a, ‖x a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _),
    ← real_inner_self_eq_norm_sq,word_inner,← prod_pow]
  simp only [real_inner_self_eq_norm_sq]

omit [DecidableEq A] [Fintype I] in
lemma word_split (e : B ⊕ C ≃ A) (x : A → Vec I) :
    word x = box (glue e I) (word (fun b => x (e (.inl b))))
      (word (fun c => x (e (.inr c)))) := by
  ext t
  exact split_simple e (fun a i => x a i ()) t

omit [DecidableEq A] [Fintype I] in
lemma word_const (x : Vec I) (t : A → I) :
    word (fun _ : A => x) t () = ∏ a, x (t a) () := rfl

lemma word_power (x y : Vec I) :
    ⟪word (fun _ : A => x),word (fun _ : A => y)⟫ = ⟪x,y⟫ ^ Fintype.card A := by
  rw [word_inner,prod_const,card_univ]

end Tensor
end Subthree.Frob
