import Masullo.QRH.MeanSquare.Rows

/-! # Divisors of Eisenstein ideals

The divisor bound `τ(n) ≤ C_s (Nn)^s` and the multiplicity bounds for the
reparametrisations `y = h f²` and `n = a b` used by the transfer estimate.
-/

noncomputable section

open NumberField Ideal UniqueFactorizationMonoid

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

/-- The ideal divisors of `n`. For `n = ⊥` this is the finite set of ideals of norm zero
that divide `⊥`, which is not used. -/
def idealDivisors (n : Ideal 𝓔) : Finset (Ideal 𝓔) := by
  classical
  exact (idealsLe (absNorm n)).filter (· ∣ n)

lemma mem_idealDivisors {n d : Ideal 𝓔} (hn : n ≠ ⊥) : d ∈ idealDivisors n ↔ d ∣ n := by
  classical
  unfold idealDivisors
  rw [Finset.mem_filter, mem_idealsLe (Nat.cast_nonneg _)]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hn))
    (map_dvd absNorm h)

/-- The divisor count is bounded by the product of `e_P + 1` over the prime powers `P^{e_P} ∥ n`. -/
lemma card_idealDivisors_le_prod {n : Ideal 𝓔} (hn : n ≠ ⊥) : (idealDivisors n).card ≤
    ∏ P ∈ (normalizedFactors n).toFinset, ((normalizedFactors n).count P + 1) :=
  General.card_idealDivisors_le_prod hn

/-- The ideal divisor bound `τ(n) ≤ C_s (Nn)^s`. -/
theorem card_idealDivisors_le {s : ℝ} (hs : 0 < s) : ∃ C ≥ (0 : ℝ), ∀ n : Ideal 𝓔, n ≠ ⊥ →
    ((idealDivisors n).card : ℝ) ≤ C * (absNorm n : ℝ) ^ s :=
  General.card_idealDivisors_le (k := CyclotomicField 3 ℚ) hs

/-- At most `τ(n)` pairs `(a, b)` in a finite set satisfy `a b = n`. -/
lemma card_filter_mul_eq_le {n : Ideal 𝓔} (hn : n ≠ ⊥) (S : Finset (Ideal 𝓔 × Ideal 𝓔)) :
    (S.filter fun p => p.1 * p.2 = n).card ≤ (idealDivisors n).card := by
  classical
  refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) ?_
  · exact (mem_idealDivisors hn).mpr ⟨p.1, by rw [mul_comm]; exact (Finset.mem_filter.mp hp).2.symm⟩
  · intro p hp q hq h
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    have h0 : p.2 ≠ ⊥ := fun h0 => hn (by rw [← hp', h0, mul_bot])
    have h1 : p.1 = q.1 := mul_right_cancel₀ h0 (by rw [hp', h, hq'])
    exact Prod.ext h1 h

/-- At most `τ(n)` pairs `(a, f)` in a finite set satisfy `a f² = n`. -/
lemma card_filter_mul_sq_eq_le {n : Ideal 𝓔} (hn : n ≠ ⊥) (S : Finset (Ideal 𝓔 × Ideal 𝓔)) :
    (S.filter fun p => p.1 * p.2 ^ 2 = n).card ≤ (idealDivisors n).card := by
  classical
  refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) ?_
  · refine (mem_idealDivisors hn).mpr ⟨p.1 * p.2, ?_⟩
    rw [← (Finset.mem_filter.mp hp).2]
    ring
  · intro p hp q hq h
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    have h0 : p.2 ^ 2 ≠ ⊥ := fun h0 => hn (by rw [← hp', h0, mul_bot])
    have h1 : p.1 = q.1 := mul_right_cancel₀ h0 (by rw [hp', h, hq'])
    exact Prod.ext h1 h

open Classical in
/-- At most `τ((y))` pairs `(h, f)` of an element and an ideal satisfy `h g_f² = y`
for any choice `g` of generators. -/
lemma card_filter_elem_mul_sq_eq_le {y : 𝓔} (hy : y ≠ 0) (g : Ideal 𝓔 → 𝓔)
    (hg : ∀ f, span {g f} = f) (S : Finset (𝓔 × Ideal 𝓔)) :
    (S.filter fun p : 𝓔 × Ideal 𝓔 => p.1 * g p.2 ^ 2 = y).card ≤
      (idealDivisors (span {y})).card := by
  classical
  have hspan : span {y} ≠ ⊥ := by simpa using hy
  refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) ?_
  · refine (mem_idealDivisors hspan).mpr ?_
    have h : span {g p.2} ∣ span {y} := span_singleton_dvd_span_singleton_iff_dvd.mpr
      ⟨p.1 * g p.2, by rw [← (Finset.mem_filter.mp hp).2]; ring⟩
    rwa [hg] at h
  · intro p hp q hq h
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    have h0 : g p.2 ^ 2 ≠ 0 := fun h0 => hy (by rw [← hp', h0, mul_zero])
    have h1 : p.1 = q.1 := mul_right_cancel₀ h0 (by rw [hp', h, hq'])
    exact Prod.ext h1 h

end Masullo.QRH.MeanSquare
