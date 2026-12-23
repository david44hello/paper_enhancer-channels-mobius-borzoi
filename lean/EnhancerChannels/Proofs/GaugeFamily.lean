-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EnhancerChannels.Defs.Basic
public import EnhancerChannels.Proofs.GaugeAlgebra
public import EnhancerChannels.Proofs.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Theorem 1B: the physical gauge family with the printed bounds -/

@[expose] public section

namespace EnhancerChannels

open Matrix

/-- The map `x ↦ (A x + B)/(C x + D)` with all four coefficients of one sign, read at `x = u - s` with `s` below `D/C` and
`B/A`, is `(a + b u)/(1 + c u)` with positive coefficients. -/
theorem shifted_response {A B C D s : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hdet : 0 < A * D - B * C)
    (hs : 0 ≤ s) (hsC : s < D / C) (hsA : s < B / A) :
    ∃ a b c : ℝ, (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < b - a * c) ∧
      ∀ x : ℝ, 0 ≤ x → (A * x + B) / (C * x + D) = (a + b * (x + s)) / (1 + c * (x + s)) := by
  have h1 : 0 < D - s * C := by
    have := (lt_div_iff₀ hC).1 hsC
    linarith
  have h2 : 0 < B - s * A := by
    have := (lt_div_iff₀ hA).1 hsA
    linarith
  refine ⟨(B - s * A) / (D - s * C), A / (D - s * C), C / (D - s * C),
    ⟨div_pos h2 h1, div_pos hA h1, div_pos hC h1, ?_⟩, fun x hx => ?_⟩
  · have : A / (D - s * C) - (B - s * A) / (D - s * C) * (C / (D - s * C)) = (A * D - B * C) / (D - s * C) ^ 2 := by
      field_simp
      ring
    rw [this]
    exact div_pos hdet (pow_pos h1 2)
  · have h3 : 0 < C * x + D := by positivity
    have h4 : 1 + C / (D - s * C) * (x + s) = (C * x + D) / (D - s * C) := by
      have h6 : C / (D - s * C) * (D - s * C) = C := div_mul_cancel₀ _ h1.ne'
      rw [eq_div_iff h1.ne']
      linear_combination (x + s) * h6
    have h5 : (B - s * A) / (D - s * C) + A / (D - s * C) * (x + s) = (A * x + B) / (D - s * C) := by
      field_simp
      ring
    rw [h4, h5, div_div_div_cancel_right₀ h1.ne']

/-- The gauge map in terms of its unshifted part. -/
theorem gaugeMap_eq (lam s V v : ℝ) : gaugeMap lam s V v = gaugeMap lam 0 V v + s := by simp [gaugeMap]

/-- `g(m + v)` in the coordinate `x = ψ_{λ,0,V}(v)`. -/
theorem eval_gauge (g : Mobius) {m lam V v : ℝ} (hlam : 0 < lam) (hV : 0 < V) (hv : v < V) :
    g.eval (m + v) = ((g.α * (m + V) + g.β) * gaugeMap lam 0 V v + lam * V * (g.α * m + g.β)) /
      ((g.γ * (m + V) + g.δ) * gaugeMap lam 0 V v + lam * V * (g.γ * m + g.δ)) := by
  have h1 : 0 < V - v := sub_pos.mpr hv
  have hg : gaugeMap lam 0 V v = lam * V * v / (V - v) := by
    unfold gaugeMap
    have : (1 : ℝ) - v / V = (V - v) / V := by field_simp
    rw [this, add_zero]
    field_simp
  have hn : (g.α * (m + V) + g.β) * gaugeMap lam 0 V v + lam * V * (g.α * m + g.β) =
      (g.α * (m + v) + g.β) * (lam * V ^ 2 / (V - v)) := by
    rw [hg]
    field_simp
    ring
  have hd : (g.γ * (m + V) + g.δ) * gaugeMap lam 0 V v + lam * V * (g.γ * m + g.δ) =
      (g.γ * (m + v) + g.δ) * (lam * V ^ 2 / (V - v)) := by
    rw [hg]
    field_simp
    ring
  rw [hn, hd, mul_div_mul_right _ _ (div_pos (mul_pos hlam (pow_pos hV 2)) h1).ne']
  rfl

theorem gaugeMap_strict {lam V v w : ℝ} (s : ℝ) (hlam : 0 < lam) (hV : 0 < V) (hv : v < w) (hw : w < V) :
    gaugeMap lam s V v < gaugeMap lam s V w := by
  have h (x : ℝ) (hx : x < V) : gaugeMap lam s V x = lam * V * (V / (V - x) - 1) + s := by
    have h1 : V - x ≠ 0 := (sub_pos.mpr hx).ne'
    unfold gaugeMap
    have : (1 : ℝ) - x / V = (V - x) / V := by field_simp
    rw [this]
    field_simp
    ring
  rw [h v (hv.trans hw), h w hw]
  have h1 : V / (V - v) < V / (V - w) := div_lt_div_of_pos_left hV (sub_pos.mpr hw) (by linarith)
  nlinarith [mul_pos hlam hV]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem thm1B_gauge_family_proved (Y : Matrix ι κ ℝ) (hpos : IsPositive Y) (_hE : 4 ≤ Fintype.card ι)
    (hP : 2 ≤ Fintype.card κ) (hcol : ∀ p, ColumnHasDistinct Y 4 p) (p₀ : κ) (g : κ → Mobius)
    (hg : ∀ p, IsOrientedNullMap Y p₀ p (g p)) (m₀ Vmax : ℝ) (hm₀ : IsLeast (Set.range fun e => Y e p₀) m₀)
    (hVmax : IsGreatest (Set.range fun e => Y e p₀ - m₀) Vmax) :
    ((Vmax : EReal) < polePlus g m₀ Vmax) ∧
    (∀ lam Vstar : ℝ, 0 < lam → Vmax < Vstar → (Vstar : EReal) < polePlus g m₀ Vmax →
      0 < sMax g m₀ lam Vstar ∧
      ∀ s, 0 ≤ s → s < sMax g m₀ lam Vstar →
        IsLeast (Set.range fun e => gaugeMap lam s Vstar (Y e p₀ - m₀)) s ∧
        ∃ a b c : κ → ℝ, (∀ p, 0 < a p ∧ 0 < b p ∧ 0 < c p ∧ 0 < b p - a p * c p) ∧
          ∀ e p, Y e p = (a p + b p * gaugeMap lam s Vstar (Y e p₀ - m₀)) /
            (1 + c p * gaugeMap lam s Vstar (Y e p₀ - m₀))) ∧
    ∀ lam s Vstar lam' s' Vstar' : ℝ, 0 < lam → Vmax < Vstar → 0 < lam' → Vmax < Vstar' →
      (∀ e, gaugeMap lam s Vstar (Y e p₀ - m₀) = gaugeMap lam' s' Vstar' (Y e p₀ - m₀)) →
      lam = lam' ∧ s = s' ∧ Vstar = Vstar' := by
  classical
  obtain ⟨⟨e₀, he₀⟩, hmin⟩ := hm₀
  obtain ⟨⟨e₁, he₁⟩, hmax⟩ := hVmax
  simp only at he₀ he₁
  have hv0 (e : ι) : 0 ≤ Y e p₀ - m₀ := sub_nonneg.mpr (hmin ⟨e, rfl⟩)
  have hvm (e : ι) : Y e p₀ - m₀ ≤ Vmax := hmax ⟨e, rfl⟩
  have hVmax0 : 0 ≤ Vmax := he₁ ▸ hv0 e₁
  -- each `g p` reads off column `p`
  have hval (p : κ) (e : ι) : Y e p = (g p).eval (Y e p₀) := by
    obtain ⟨-, hker, hsign⟩ := hg p
    have hne : (g p).γ * Y e p₀ + (g p).δ ≠ 0 := by
      rcases hsign with h | h
      · exact (h e).ne'
      · exact (h e).ne
    have hk := congrFun hker e
    simp [mulVec, dotProduct, Fin.sum_univ_four, hadamardLift, nullVector] at hk
    unfold Mobius.eval
    rw [eq_div_iff hne]
    linear_combination hk
  -- no pole between the smallest and the largest value
  have hsame (p : κ) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ Vmax) :
      0 < ((g p).γ * m₀ + (g p).δ) * ((g p).γ * (m₀ + v) + (g p).δ) := by
    obtain ⟨-, -, hsign⟩ := hg p
    have hY1 : Y e₁ p₀ = m₀ + Vmax := by linarith
    rcases hsign with h | h
    · have a0 := h e₀
      have a1 := h e₁
      rw [he₀] at a0
      rw [hY1] at a1
      refine mul_pos a0 ?_
      rcases le_total 0 (g p).γ with hγ | hγ
      · nlinarith [mul_nonneg hγ h0]
      · nlinarith [mul_le_mul_of_nonpos_left h1 hγ]
    · have a0 := h e₀
      have a1 := h e₁
      rw [he₀] at a0
      rw [hY1] at a1
      refine mul_pos_of_neg_of_neg a0 ?_
      rcases le_total 0 (g p).γ with hγ | hγ
      · nlinarith [mul_le_mul_of_nonneg_left h1 hγ]
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg hγ h0]
  have hκ : Nonempty κ := ⟨p₀⟩
  refine ⟨?_, ?_, ?_⟩
  · -- `V_max < V⁺_pole`: finitely many poles
    let S : Set EReal := {x | ∃ p, ∃ v : ℝ, x = v ∧ Vmax < v ∧ (g p).γ * (m₀ + v) + (g p).δ = 0}
    have hfin : S.Finite := by
      refine (Set.finite_range fun p : κ => ((-(g p).δ / (g p).γ - m₀ : ℝ) : EReal)).subset ?_
      rintro x ⟨p, v, rfl, -, hv⟩
      have hγ : (g p).γ ≠ 0 := by
        intro h0
        have hδ : (g p).δ = 0 := by simpa [h0] using hv
        have := (hg p).1
        simp [Mobius.det, h0, hδ] at this
      have hv' : -(g p).δ / (g p).γ - m₀ = v := by
        rw [sub_eq_iff_eq_add, div_eq_iff hγ]
        linarith
      exact ⟨p, by simp only [hv']⟩
    change (Vmax : EReal) < sInf S
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h, sInf_empty]
      exact EReal.coe_lt_top _
    · obtain ⟨p, v, hx, hv, -⟩ := h.csInf_mem hfin
      rw [hx]
      exact_mod_cast hv
  · intro lam Vstar hlam hV hpole
    have hV0 : 0 < Vstar := hVmax0.trans_lt hV
    have hL : 0 < lam * Vstar := mul_pos hlam hV0
    -- no pole up to `V*` either
    have hstar (p : κ) : 0 < ((g p).γ * m₀ + (g p).δ) * ((g p).γ * (m₀ + Vstar) + (g p).δ) := by
      have hle : (0 : ℝ) ≤ Vstar := hV0.le
      have := Mobius.same_endpoints (f := fun v => (g p).γ * (m₀ + v) + (g p).δ) hle (by fun_prop) (by
        intro v hv h0
        rcases le_or_gt v Vmax with h | h
        · exact (hsame p hv.1 h).ne' (by rw [h0, mul_zero])
        · have hx : polePlus g m₀ Vmax ≤ (v : EReal) := sInf_le ⟨p, v, rfl, h, h0⟩
          exact absurd (hpole.trans_le hx) (not_lt.mpr (by exact_mod_cast hv.2)))
      simpa using this
    -- normalised positive coefficients
    have hcoef (p : κ) : ∃ A B C' D : ℝ, 0 < A ∧ 0 < B ∧ 0 < D ∧ 0 < A * D - B * C' ∧
        gaugePole (g p) m₀ lam Vstar = -(D / C') ∧ gaugeZero (g p) m₀ lam Vstar = -(B / A) ∧ 0 < C' ∧
        ∀ e, Y e p = (A * gaugeMap lam 0 Vstar (Y e p₀ - m₀) + B) / (C' * gaugeMap lam 0 Vstar (Y e p₀ - m₀) + D) := by
      set σ : ℝ := (g p).γ * m₀ + (g p).δ with hσ
      have hσ0 : σ ≠ 0 := left_ne_zero_of_mul (hstar p).ne'
      have hdet := (hg p).1
      have hC : 0 < σ * ((g p).γ * (m₀ + Vstar) + (g p).δ) := hstar p
      have hy0 : 0 < (g p).eval m₀ := by
        have := hpos e₀ p
        rwa [hval p e₀, he₀] at this
      have hB : 0 < σ * ((g p).α * m₀ + (g p).β) := by
        have h : (g p).eval m₀ = ((g p).α * m₀ + (g p).β) / σ := rfl
        rw [h] at hy0
        have h2 := mul_pos hy0 (sq_pos_of_ne_zero hσ0)
        have h3 : ((g p).α * m₀ + (g p).β) / σ * σ ^ 2 = σ * ((g p).α * m₀ + (g p).β) := by field_simp
        rwa [h3] at h2
      have hid : ((g p).α * (m₀ + Vstar) + (g p).β) * σ - ((g p).α * m₀ + (g p).β) * ((g p).γ * (m₀ + Vstar) + (g p).δ) =
          (g p).det * Vstar := by
        rw [hσ]
        unfold Mobius.det
        ring
      have hA : 0 < σ * ((g p).α * (m₀ + Vstar) + (g p).β) := by
        have h1 : 0 < ((g p).α * m₀ + (g p).β) * ((g p).γ * (m₀ + Vstar) + (g p).δ) := by
          have h2 := mul_pos hB hC
          have h3 : σ * ((g p).α * m₀ + (g p).β) * (σ * ((g p).γ * (m₀ + Vstar) + (g p).δ)) =
              σ ^ 2 * (((g p).α * m₀ + (g p).β) * ((g p).γ * (m₀ + Vstar) + (g p).δ)) := by ring
          rw [h3] at h2
          exact (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hσ0)).1 h2
        nlinarith [mul_pos hdet hV0]
      refine ⟨σ * ((g p).α * (m₀ + Vstar) + (g p).β), lam * Vstar * (σ * ((g p).α * m₀ + (g p).β)),
        σ * ((g p).γ * (m₀ + Vstar) + (g p).δ), lam * Vstar * (σ * σ), hA, mul_pos hL hB,
        mul_pos hL (mul_self_pos.mpr hσ0), ?_, ?_, ?_, hC, fun e => ?_⟩
      · have : σ * ((g p).α * (m₀ + Vstar) + (g p).β) * (lam * Vstar * (σ * σ)) -
            lam * Vstar * (σ * ((g p).α * m₀ + (g p).β)) * (σ * ((g p).γ * (m₀ + Vstar) + (g p).δ)) =
            lam * Vstar * σ ^ 2 * ((g p).det * Vstar) := by
          rw [← hid]
          ring
        rw [this]
        positivity
      · unfold gaugePole
        rw [← hσ, neg_div, ← mul_assoc, mul_comm (lam * Vstar) σ, mul_assoc, mul_div_mul_left _ _ hσ0,
          mul_comm σ (lam * Vstar)] <;> ring_nf
      · unfold gaugeZero
        rw [neg_div, show lam * Vstar * (σ * ((g p).α * m₀ + (g p).β)) = σ * (lam * Vstar * ((g p).α * m₀ + (g p).β)) by ring,
          mul_div_mul_left _ _ hσ0]
      · have h := eval_gauge (g p) (m := m₀) hlam hV0 ((hvm e).trans_lt hV)
        rw [add_sub_cancel] at h
        rw [hval p e, h, ← mul_div_mul_left _ _ hσ0]
        congr 1 <;> ring
    choose A B C' D hA hB hD hdet hpoleEq hzeroEq hC hform using hcoef
    have hterm (p : κ) : min |gaugePole (g p) m₀ lam Vstar|
        (if gaugeZero (g p) m₀ lam Vstar < 0 then |gaugeZero (g p) m₀ lam Vstar| else |gaugePole (g p) m₀ lam Vstar|) =
        min (D p / C' p) (B p / A p) := by
      have h1 : 0 < D p / C' p := div_pos (hD p) (hC p)
      have h2 : 0 < B p / A p := div_pos (hB p) (hA p)
      rw [hpoleEq, hzeroEq, ite_eq_left (neg_neg_of_pos h2), abs_neg, abs_neg, abs_of_pos h1, abs_of_pos h2]
    have hsM : sMax g m₀ lam Vstar = ⨅ p, min (D p / C' p) (B p / A p) := by
      unfold sMax
      exact iInf_congr hterm
    have hbdd : BddBelow (Set.range fun p => min (D p / C' p) (B p / A p)) := (Set.finite_range _).bddBelow
    refine ⟨?_, fun s hs0 hs => ⟨?_, ?_⟩⟩
    · rw [hsM]
      obtain ⟨p, hp⟩ := exists_eq_ciInf_of_finite (f := fun p => min (D p / C' p) (B p / A p))
      rw [← hp]
      exact lt_min (div_pos (hD p) (hC p)) (div_pos (hB p) (hA p))
    · refine ⟨⟨e₀, by simp [he₀, gaugeMap]⟩, ?_⟩
      rintro _ ⟨e, rfl⟩
      simp only
      rcases (hv0 e).eq_or_lt with h | h
      · rw [← h]
        simp [gaugeMap]
      · have := gaugeMap_strict s hlam hV0 h ((hvm e).trans_lt hV)
        have h0 : gaugeMap lam s Vstar 0 = s := by simp [gaugeMap]
        rw [h0] at this
        exact this.le
    · have hs' (p : κ) : s < D p / C' p ∧ s < B p / A p := by
        rw [hsM] at hs
        exact lt_min_iff.1 (hs.trans_le (ciInf_le hbdd p))
      choose a b c hpos' hresp using fun p =>
        shifted_response (hA p) (hB p) (hC p) (hD p) (hdet p) hs0 (hs' p).1 (hs' p).2
      refine ⟨a, b, c, hpos', fun e p => ?_⟩
      have hx : 0 ≤ gaugeMap lam 0 Vstar (Y e p₀ - m₀) := by
        unfold gaugeMap
        have h1 : 0 < 1 - (Y e p₀ - m₀) / Vstar := sub_pos.mpr ((div_lt_one hV0).2 ((hvm e).trans_lt hV))
        have := hv0 e
        positivity
      rw [hform p e, hresp p _ hx, gaugeMap_eq lam s]
  · intro lam s V lam' s' V' hlam hV hlam' hV' heq
    have hV0 : 0 < V := hVmax0.trans_lt hV
    have hV0' : 0 < V' := hVmax0.trans_lt hV'
    have hs : s = s' := by
      have := heq e₀
      simpa [he₀, gaugeMap] using this
    subst hs
    obtain ⟨i, j, k, hij, hjk⟩ := Mobius.three_samples (hcol p₀)
    have hcross (e : ι) (h0 : 0 < Y e p₀ - m₀) :
        lam * V * (V' - (Y e p₀ - m₀)) = lam' * V' * (V - (Y e p₀ - m₀)) := by
      have h1 := heq e
      have h2 : V - (Y e p₀ - m₀) ≠ 0 := (sub_pos.mpr ((hvm e).trans_lt hV)).ne'
      have h3 : V' - (Y e p₀ - m₀) ≠ 0 := (sub_pos.mpr ((hvm e).trans_lt hV')).ne'
      have e1 : (1 : ℝ) - (Y e p₀ - m₀) / V = (V - (Y e p₀ - m₀)) / V := by field_simp
      have e2 : (1 : ℝ) - (Y e p₀ - m₀) / V' = (V' - (Y e p₀ - m₀)) / V' := by field_simp
      simp only [gaugeMap, add_left_inj, e1, e2] at h1
      field_simp at h1
      have := mul_left_cancel₀ h0.ne' (show (Y e p₀ - m₀) * (lam * V * (V' - (Y e p₀ - m₀))) =
        (Y e p₀ - m₀) * (lam' * V' * (V - (Y e p₀ - m₀))) by linear_combination (Y e p₀ - m₀) * h1)
      exact this
    have hi := hv0 i
    have hj := hcross j (by linarith)
    have hk := hcross k (by linarith)
    have hprod : lam * V = lam' * V' := by
      have : (lam * V - lam' * V') * (Y k p₀ - Y j p₀) = 0 := by linear_combination hj - hk
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    have hVV : V = V' := by
      have h1 : lam * V * (V' - V) = 0 := by
        rw [← hprod] at hj
        linear_combination hj
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h (mul_pos hlam hV0).ne'
      · linarith
    subst hVV
    exact ⟨mul_right_cancel₀ hV0.ne' hprod, rfl, rfl⟩

end EnhancerChannels
