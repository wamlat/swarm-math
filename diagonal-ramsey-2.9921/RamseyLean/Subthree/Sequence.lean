import Subthree.Sample

/-! Failure of admissibility yields a sequence of actual maximizers, with
a common positive shift bound and joint limiting densities. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Topology

variable {s : Setting} {P : Plan s}

lemma State.inactive (x : State P) (h : s.u = 0) : Matrix.den x.blue = 1 := by
  let st := x.witness.top.blue_stat (Nat.zero_lt_of_lt x.K.hn)
  have hd : x.witness.top.μ.mean x.blue.ratio = 1 :=
    (Scale.Maximal.shift st x.witness.top.pos x.K.hn).1
  have he : x.blue.H = fun _ _ => 1 :=
    funext (fun i => funext (x.blue.inactive (x.K.bzero.mpr h) i))
  unfold Overlaps.Cert.Arm.ratio Overlaps.Cert.Arm.Δ Weights.excess at hd
  simp only [he,Weights.mean_const] at hd
  have hne : 1 - P.z - x.blue.β ≠ 0 := fun h0 => by simp [h0] at hd
  rw [div_eq_iff hne] at hd
  unfold Matrix.den
  linarith

structure Run (P : Plan s) where
  δ : ℝ
  γ : ℝ
  c : ℝ
  hd : 0 < δ
  hg : 0 < γ
  hc : 0 < c
  redLoss : δ < 1/s.w
  blueLoss : 0 < s.u → δ < s.u/s.w
  x : ℕ → State P
  grows : Tendsto (fun i => (x i).N) atTop atTop
  power : ∀ i, (x i).K.n = ⌊γ*((x i).N:ℝ)⌋₊
  loss : ∀ i, (x i).K.δ = δ
  shifts : ∀ i, (x i).c = c
  d₁ : ℝ
  d₂ : ℝ
  hd₁ : d₁ ∈ Set.Icc P.p 1
  hd₂ : d₂ ∈ Set.Icc P.z 1
  left : Tendsto (fun i => Matrix.den (x i).red) atTop (𝓝 d₁)
  right : Tendsto (fun i => Matrix.den (x i).blue) atTop (𝓝 d₂)

theorem Run.inactive (r : Run P) (h : s.u = 0) : r.d₂ = 1 :=
  tendsto_nhds_unique r.right
    (by simp only [fun i => (r.x i).inactive h]; exact tendsto_const_nhds)

/-- Negating the eventual assertion and discarding small powers is a
choice of finite witnesses. No graph limit is assumed in this lemma. -/
lemma of_failure (hn : ¬ P.Admissible) : Nonempty (Run P) := by
  have hw := s.hw
  let b := if 0 < s.u then s.u/s.w else (1:ℝ)
  have hb : 0 < b := by unfold b; split <;> [exact div_pos ‹_› hw;exact one_pos]
  have hu : 0 < 1/s.w := by positivity
  unfold Plan.Admissible at hn
  push Not at hn
  obtain ⟨D,hD,fail⟩ := hn
  obtain ⟨δ,hd,hδ⟩ := exists_between (lt_min hD (lt_min hu hb))
  obtain ⟨hD',hr,hb'⟩ := lt_min_iff.mp hδ |>.imp_right lt_min_iff.mp
  have hl : 0 < s.u → δ < s.u/s.w := by
    intro h
    simpa [b,h] using hb'
  obtain ⟨γ,c,hg,hc,hf⟩ := fail δ hd hD'.le
  have many (m : ℕ) : ∃ x : State P, m ≤ x.N ∧ x.K.n = ⌊γ*(x.N:ℝ)⌋₊ ∧
      x.K.δ = δ ∧ x.c = c := by
    have hlim := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (100/γ))
    obtain ⟨N,hbad,hN,ht⟩ := (hf.and_eventually ((eventually_ge_atTop m).and hlim)).exists
    obtain ⟨K,hk,hd',V,ft,de,C,W,Y,Z,a,b,hw'⟩ := hbad
    have hn' : 100 ≤ K.n := by
      rw [hk]
      apply Nat.le_floor
      push_cast
      rw [mul_comm]
      exact (div_le_iff₀ hg).mp ht
    exact ⟨@State.mk s P V ft de C W Y Z a b K N c hn' hw',hN,hk,hd',rfl⟩
  choose x hx hp hd' hc' using many
  have hgrows : Tendsto (fun i => (x i).N) atTop atTop := tendsto_atTop_mono hx tendsto_id
  have hpair (i : ℕ) : (Matrix.den (x i).red,Matrix.den (x i).blue) ∈
      Set.Icc P.p 1 ×ˢ Set.Icc P.z 1 := by
    refine ⟨⟨?_,(x i).red_degree⟩,?_,(x i).blue_degree⟩
    · unfold Matrix.den; linarith only [(x i).red.bp]
    · unfold Matrix.den; linarith only [(x i).blue.bp]
  obtain ⟨⟨a,b'⟩, hdens, φ, hφ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hpair
  rw [nhds_prod_eq] at hlim
  exact ⟨⟨δ,γ,c,hd,hg,hc,hr,hl,x ∘ φ,hgrows.comp hφ.tendsto_atTop,
    fun i => hp _,fun i => hd' _,fun i => hc' _,a,b',hdens.1,hdens.2,hlim.fst,hlim.snd⟩⟩

end Subthree
