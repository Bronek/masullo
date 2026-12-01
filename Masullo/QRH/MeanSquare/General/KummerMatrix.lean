import Masullo.QRH.MeanSquare.General.Kummer
import Masullo.QRH.MeanSquare.General.RowEnlargement
import Masullo.QRH.MeanSquare.General.FiveErrors

/-! # The sieve matrix on good ideals for a system of local Hilbert pairings -/

noncomputable section

open Classical NumberField Ideal IsDedekindDomain HeightOneSpectrum UniqueFactorizationMonoid Finset

namespace Masullo.QRH.MeanSquare.General

variable {K : Type} [Field K] [NumberField K]
local notation "𝓘" => Ideal (𝓞 K)
local notation "𝓟" => HeightOneSpectrum (𝓞 K)
local notation "Cl" v => Units.ModPow (adicCompletion K v) 2

/-- Hilbert pairings on the local groups modulo squares in both arguments. -/
abbrev SquarePairings (K : Type) [Field K] [NumberField K] := ∀ v : HeightOneSpectrum (𝓞 K),
  Units.ModPow (v.adicCompletion K) 2 →* (Units.ModPow (v.adicCompletion K) 2 →* ℤˣ)

/-- The associated characters on the whole local multiplicative group. -/
def SquarePairings.local (B : SquarePairings K) : LocalPairings K := fun v =>
  (MonoidHom.compHom' (QuotientGroup.mk' _)).comp (B v)

private def signCast : ℤˣ →* ℂ := (Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)

private lemma norm_signCast (u : ℤˣ) : ‖signCast u‖ = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [signCast]

/-- At good primes the ideal value is the local sign unless the prime divides the
index. These values suffice for the sieve, whose rows are prime to the bad set. -/
def goodPrimeValue (x : 𝓘 → Kˣ) (B : SquarePairings K) (π : ∀ v : 𝓟, (v.adicCompletion K)ˣ)
    (b p : 𝓘) : ℂ :=
  if hp : Prime p then
    let v : 𝓟 := ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    if p ∣ b then 0 else signCast (B v (kummerClass x b v) (π v : Cl v))
  else 0

def goodIdealCharacter (x : 𝓘 → Kˣ) (B : SquarePairings K)
    (π : ∀ v : 𝓟, (v.adicCompletion K)ˣ) (b : 𝓘) : 𝓘 →*₀ ℂ :=
  fromPrimeValues (goodPrimeValue x B π b)

private lemma fromPrimeValues_norm (f : 𝓘 → ℂ) (hf : ∀ p, ‖f p‖ ≤ 1) (a : 𝓘) :
    ‖fromPrimeValues f a‖ ≤ 1 := by
  by_cases h : a = 0
  · rw [h, map_zero, norm_zero]; exact zero_le_one
  change ‖if a = 0 then 0 else ((normalizedFactors a).map f).prod‖ ≤ 1
  rw [ite_eq_right h]
  generalize normalizedFactors a = t
  induction t using Multiset.induction_on with
  | empty => simp
  | cons p q ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hf p) (norm_nonneg _)).trans (by simpa using ih)

variable (x : Ideal (𝓞 K) → Kˣ) (B : SquarePairings K)
variable (π : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ)

/-- The uniformiser extension to all rows is multiplicative in the index. -/
lemma goodIdealCharacter_index_mul {d b : 𝓘} (hd : d ≠ 0) (hb : b ≠ 0) (a : 𝓘) :
    goodIdealCharacter x B π (d*b) a = goodIdealCharacter x B π d a * goodIdealCharacter x B π b a := by
  unfold goodIdealCharacter
  rw [← fromPrimeValues_mul]
  apply fromPrimeValues_congr
  intro p hp
  have pr := prime_of_normalized_factor _ hp
  by_cases h₁ : p ∣ d <;> by_cases h₂ : p ∣ b <;>
    simp [goodPrimeValue, pr, pr.dvd_mul, h₁, h₂, kummerClass_mul x hd hb]

theorem goodIdealCharacter_entries (s : 𝓘) :
    MultiplicativeEntries s (fun a b => goodIdealCharacter x B π b a) where
  norm_le a b := fromPrimeValues_norm _ (fun p => by
    unfold goodPrimeValue
    split
    · dsimp only
      split <;> simp [norm_signCast]
    · simp) a
  mul a d b _ hs _ := by
    have hd := (squarefree_mul_iff.mp hs).2.1.ne_zero
    have hb := (squarefree_mul_iff.mp hs).2.2.ne_zero
    exact goodIdealCharacter_index_mul x B π hd hb a

lemma goodIdealCharacter_prime {p b : 𝓘} (hp : Prime p) :
    (p ∣ b → goodIdealCharacter x B π b p = 0) ∧ (¬p ∣ b → goodIdealCharacter x B π b p ^ 2 = 1) := by
  have he : goodIdealCharacter x B π b p = goodPrimeValue x B π b p := by
    simp [goodIdealCharacter, fromPrimeValues, show p ≠ ⊥ from hp.ne_zero, normalizedFactors_irreducible hp.irreducible]
  rw [he]
  constructor
  · intro h; simp [goodPrimeValue, hp, h]
  · intro h
    simp only [goodPrimeValue, hp, ↓reduceDIte, h, ↓reduceIte]
    rw [← map_pow, Int.units_sq, map_one]

/-- The short-interval prime count suffices for row enlargement for the comparison matrix. -/
theorem kummerRowEnlargement {s : 𝓘} (hc : ShortIntervalPrimes s) :
    RowEnlargement s (fun a b => goodIdealCharacter x B π b a) :=
  rowEnlargement_of_primeCount hc (goodIdealCharacter_entries x B π s).norm_le
    (fun _ _ hp _ _ _ => goodIdealCharacter_prime x B π hp)

/-- Global reciprocity for the supplied prime parameters and Hilbert pairings,
restricted to the good squarefree indices. J. S. Milne, *Class Field Theory* v4.03,
III Remark 4.8, p. 115, and V Theorem 5.3(a) and Example 5.4, p. 179 (Hilbert product formula). The totally
positive prime parameters have prescribed divisor away from the bad set. -/
def KummerReciprocity (S : Finset 𝓟) : Prop :=
  let s := ∏ v ∈ S, v.asIdeal
  ∀ a b : 𝓘, Squarefree a → Squarefree b → IsCoprime a s → IsCoprime b s →
    goodIdealCharacter x B π a b =
      signCast (∏ v ∈ S, B v (kummerClass x a v) (kummerClass x b v)) * goodIdealCharacter x B π b a

/-- [(13)](../../../../docs/gl-sieve/report.md#eq-13 "Report, §5") with the reciprocity-group factor paid at transposition. -/
theorem kummerTranspose (S : Finset 𝓟) (recip : KummerReciprocity x B π S)
    {X Y L : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hL : 0 ≤ L) :
    let s := ∏ v ∈ S, v.asIdeal
    let H := fun a b => goodIdealCharacter x B π b a
    SieveBound (sieveIdeals s Y) (sieveIdeals s X) H L →
    SieveBound (sieveIdeals s X) (sieveIdeals s Y) H
      (Nat.card ((v : S) → Cl v.val) * L) := by
  intro s H h
  let V := (v : S) → Cl v.val
  let : Finite V := finiteAdicProfiles S
  let : Fintype V := Fintype.ofFinite V
  let cls (a : 𝓘) : V := fun v => kummerClass x a v.val
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  apply SieveBound.of_col_fibres univ cls (fun _ _ => mem_univ _)
  intro u _
  let cols := (sieveIdeals s Y).filter (cls · = u)
  have bound := h.restrict (show cols ⊆ _ from filter_subset _ _) subset_rfl
  apply SieveBound.transpose (H := fun b a => H a b) _ hL
  intro z
  let θ (a : 𝓘) := signCast (∏ v : S, B v.val (u v) (kummerClass x a v.val))
  have he (b : 𝓘) (hb : b ∈ cols) (a : 𝓘) (ha : a ∈ sieveIdeals s X) : H a b = θ a * H b a := by
    obtain ⟨hy,hu⟩ := mem_filter.mp hb
    have h₁ := ((mem_cutoff hY).mp hy).2
    have h₂ := ((mem_cutoff hX).mp ha).2
    have hsign : (∏ v ∈ S, B v (kummerClass x b v) (kummerClass x a v)) =
        ∏ v : S, B v.val (u v) (kummerClass x a v.val) := by
      rw [← hu]
      exact (Finset.prod_coe_sort S _).symm
    simpa only [H, θ, ← hsign] using recip b a h₁.1 h₂.1 h₁.2 h₂.2
  have hw (a : 𝓘) : ‖z a * θ a‖ = ‖z a‖ := by rw [norm_mul, norm_signCast, mul_one]
  calc _ = ∑ b ∈ cols, ‖∑ a ∈ sieveIdeals s X, (z a * θ a) * H b a‖^2 :=
          sum_congr rfl fun b hb => congrArg (fun q : ℂ => ‖q‖^2) (sum_congr rfl fun a ha => by change z a * H a b = _; rw [he b hb a ha]; ring)
       _ ≤ _ := by simpa only [hw] using bound (fun a => z a * θ a)

/-- Full-cutoff estimate [(13)](../../../../docs/gl-sieve/report.md#eq-13 "Report, §5"), with the large exponent on the row length. -/
theorem kummerTransposedCutoff (S : Finset 𝓟) (recip : KummerReciprocity x B π S)
    {α η : ℝ} (hα : 1 ≤ α) (hη : 0 < η) :
    let s := ∏ v ∈ S, v.asIdeal
    let H := fun a b => goodIdealCharacter x B π b a
    ShellExponent s H α → ∃ C ≥ (0 : ℝ), ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
      SieveBound (sieveIdeals s X) (sieveIdeals s Y) H (C*(X*Y)^η*(Y + X^α)) := by
  intro s H h
  obtain ⟨C,hC,hbound⟩ := fullCutoff_of_shellExponent (goodIdealCharacter_entries x B π s).norm_le hα h hη
  refine ⟨Nat.card ((v : S) → Cl v.val)*C, by positivity, fun X Y hX hY => ?_⟩
  have hx := zero_le_one.trans hX
  have hy := zero_le_one.trans hY
  have ht := kummerTranspose x B π S recip hx hy (by positivity) (hbound Y X hY hX)
  rwa [mul_comm Y X, ← mul_assoc, ← mul_assoc] at ht

end Masullo.QRH.MeanSquare.General
