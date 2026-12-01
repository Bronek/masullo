import Masullo.QRH.MeanSquare.General.KummerMatrix
import Masullo.QRH.MeanSquare.General.ArithmeticErrors
import Masullo.QRH.MeanSquare.General.MellinSummation

/-! # The finite fixed-gcd lemma for Kummer characters of a number field -/

noncomputable section

open Classical Ideal NumberField IsDedekindDomain HeightOneSpectrum UniqueFactorizationMonoid Finset

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
local notation "𝓟" => HeightOneSpectrum (𝓞 k)

def badRadical (S : Finset 𝓟) : 𝓘 := ∏ v ∈ S, v.asIdeal

theorem squarefree_badRadical (S : Finset 𝓟) : Squarefree (badRadical S) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime _ (fun v _ => v.prime.squarefree)
  intro v _ w _ h
  exact (Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal
    (fun he => h (HeightOneSpectrum.ext he)))).isRelPrime

lemma avoids_badRadical {S : Finset 𝓟} {a : 𝓘} (h : IsCoprime a (badRadical S)) (v : 𝓟) (hv : v ∈ S) :
    ¬v.asIdeal ∣ a := by
  intro hd
  exact v.prime.not_isUnit (isCoprime_self.mp ((h.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right
    (Finset.dvd_prod_of_mem HeightOneSpectrum.asIdeal hv)))

/-- Construct a row block from its two-variable cutoffs, using a counting constant
chosen once for the field and the maximum divisor count through `2P`. -/
def ErrorBlock.ofCutoffBounds {s : 𝓘} {H : 𝓘 → 𝓘 → ℂ} {B P : ℝ} (hP : 0 < P)
    (rows : Finset 𝓘) (subset : rows ⊆ sieveIdeals s (2*B)) (lo : ∀ a ∈ rows, B ≤ absNorm a)
    (L : ℕ → ℝ) (bound : ∀ i ∈ range (Nat.size ⌊2*P⌋₊), 0 ≤ L i ∧
      SieveBound (sieveIdeals s (2*B)) (sieveIdeals s (2*P/2^i)) H (L i)) : ErrorBlock s H where
  B := B
  P := P
  posP := hP
  rows := rows
  subset := subset
  lower := lo
  C := max 0 (exists_card_idealsLe_le k).choose
  nonnegC := le_max_left _ _
  count y hy := ((exists_card_idealsLe_le k).choose_spec y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hy))
  T := ((sieveIdeals s (2*P)).sup (fun a => (idealDivisors a).card) : ℕ)
  divisors a ha := by exact_mod_cast Finset.le_sup (f := fun a : 𝓘 => (idealDivisors a).card) (mem_filter.mp ha).1
  L := L
  cutoff := bound

variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)

/-- At every prime use the uniformiser value for an unramified local character
and zero for positive conductor exponent. -/
def kummerPrimeValue (b p : 𝓘) : ℂ :=
  if hp : Prime p then
    let v := HeightOneSpectrum.ofPrime hp
    if localConductorExponent v (B.local v (kummerClass x b v)) = 0 then
      (((B v (kummerClass x b v) (π v) : ℤˣ) : ℤ) : ℂ) else 0
  else 0

def kummerIdealCharacter (b : 𝓘) : 𝓘 →*₀ ℂ := fromPrimeValues (kummerPrimeValue x B π b)

/-- For equal profiles the primitive product has trivial local character on S.
Its values on every ideal agree with the product of the two uniformiser extensions. -/
theorem kummerProductValue (S : Finset 𝓟) (ht : KummerTameConductor S x B.local)
    {b c : 𝓘} (hb : Squarefree b) (hc : Squarefree c) (hbc : IsCoprime b c)
    (hg : IsCoprime (b*c) (badRadical S)) (hcl : ∀ v ∈ S, kummerClass x b v = kummerClass x c v)
    (a : 𝓘) :
    kummerIdealCharacter x B π (b*c) a = goodIdealCharacter x B π b a * goodIdealCharacter x B π c a := by
  rw [← goodIdealCharacter_index_mul x B π hb.ne_zero hc.ne_zero]
  apply fromPrimeValues_congr
  intro p hp
  have pr := prime_of_normalized_factor p hp
  let v := HeightOneSpectrum.ofPrime pr
  have hv : v.asIdeal = p := rfl
  have hs := squarefree_mul_iff.mpr ⟨hbc.isRelPrime,hb,hc⟩
  have he : (localConductorExponent v (B.local v (kummerClass x (b*c) v)) = 0) ↔ ¬ p ∣ b*c := by
    by_cases h : v ∈ S
    · have hcl' : kummerClass x (b*c) v = 1 := by
        rw [kummerClass_mul x hb.ne_zero hc.ne_zero, hcl v h, ← sq, Units.ModPow.pow_eq_one]
      rw [hcl', map_one, localConductorExponent_one]
      exact iff_of_true rfl (avoids_badRadical hg v h)
    · rw [ht _ hs (avoids_badRadical hg) v h, hv, multiplicity_eq_zero (pr.finiteMultiplicity_iff_ne_zero.mpr hs.ne_zero)]
  by_cases hd : p ∣ b*c
  · simpa only [kummerPrimeValue, pr, ↓reduceDIte, goodPrimeValue, hd, ↓reduceIte] using
      (ite_eq_right (he.not.mpr (not_not.mpr hd)) : (if localConductorExponent v (B.local v (kummerClass x (b*c) v)) = 0 then
        (((B v (kummerClass x (b*c) v) (π v) : ℤˣ) : ℤ) : ℂ) else 0) = 0)
  · simp only [kummerPrimeValue, pr, ↓reduceDIte, goodPrimeValue, hd, ↓reduceIte]
    change (if localConductorExponent v (B.local v (kummerClass x (b*c) v)) = 0 then _ else _) = _
    rw [ite_eq_left (he.mpr hd)]
    rfl

variable (S : Finset (HeightOneSpectrum (𝓞 k)))
local notation "s₀" => badRadical S
local notation "β" => fun a b => goodIdealCharacter x B π b a

/-- Choose the two residues, kernel constant, signature exponent and column phases
of the fixed-gcd estimate once the two square summations are supplied. -/
def kummerFixedGcdData {W H : ℝ → ℂ} {J : Bool → ℝ → ℂ} (hs : SquareWeightSummation k W H J)
    (Q : ErrorBlock s₀ β) (hB : 0 < Q.B) {g : 𝓘} (hg : Squarefree g)
    {M Ξ : ℝ} (hM : 0 < M) (hΞ : 0 < Ξ) (w : 𝓘 → ℂ) : Q.FixedGcdData where
  g := g
  goodG := hg
  goodS := squarefree_badRadical S
  M := M
  posM := hM
  posB := hB
  Ξ := Ξ
  posΞ := hΞ
  Lsec := ⌈4*Ξ^2 / (ErrorBlock.FixedGcdData.lambda (s := s₀))^2⌉₊
  aW := halfMoment k W
  c₁ := zeroResidue k W true
  J₀ := J false
  J₁ := J true
  r := Fintype.card (InfinitePlace k) - 1
  C := hs.logBounds.choose
  nonnegC := hs.logBounds.choose_spec.1
  directBound := hs.logBounds.choose_spec.2 false
  dualBound := hs.logBounds.choose_spec.2 true
  w := w
  θ h b := goodIdealCharacter x B π b h
  phase _ _ := (goodIdealCharacter_entries x B π s₀).norm_le _ _

/-- The corrected [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4") on the five arithmetic sums for the Kummer matrix. The
only input about the two small matrices is their respective sieve bounds in Q.
The constant from the kernels depends on the field, bad set and fixed transforms. -/
theorem kummerFixedGcdEstimate (ht : KummerTameConductor S x B.local)
    {W H : ℝ → ℂ} {J : Bool → ℝ → ℂ} (hs : SquareWeightSummation k W H J)
    (Q : ErrorBlock s₀ β) (hB : 0 < Q.B) {g : 𝓘} (hg : Squarefree g)
    {M Ξ R Z : ℝ} (hM : 0 < M) (hΞ : 0 < Ξ) (hR : 1 ≤ R) (hΞR : Ξ ≤ R) (hZ : 0 ≤ Z)
    (w : 𝓘 → ℂ) (support : ∀ b ∈ shell s₀ Q.P, w b ≠ 0 → IsCoprime g b)
    (profile : ∀ b ∈ shell s₀ Q.P, ∀ c ∈ shell s₀ Q.P,
      w b ≠ 0 → w c ≠ 0 → ∀ v ∈ S, kummerClass x b v = kummerClass x c v)
    (i : FixedGcdError) :
    let D := kummerFixedGcdData x B π S hs Q hB hg hM hΞ w
    (∀ e ∈ idealDivisors (s₀*g), ∀ m ∈ Q.scales, ∀ n ∈ Q.scales,
      (D.region i e).meets (if i.dual then 1 else absNorm e) (ErrorBlock.divisorScale m n) →
      D.weight i e m n * Q.geom m n ≤ Z) →
    ‖D.arithmeticError i (fun p => kummerIdealCharacter x B π (p.1*p.2))‖ ≤
      (2*Q.C*D.kernelConstant) * (if i.dual then (2:ℝ)^(normalizedFactors s₀).toFinset.card else 1) *
      (idealDivisors (s₀*g)).card * (Nat.size ⌊2*Q.P⌋₊ : ℝ)^2 * Q.T^2 *
      D.secondaryLoss i R * Q.energy w * Z := by
  intro D hm
  apply D.arithmeticFixedGcdEstimate (goodIdealCharacter_entries x B π s₀) i _ _ _ _ hR hΞR hZ hm
  · intro p hp hwb hwc
    obtain ⟨hb,hc⟩ := mem_product.mp (mem_filter.mp hp).1
    have hb' := ((mem_shell Q.posP.le).mp hb).2.2.2
    have hc' := ((mem_shell Q.posP.le).mp hc).2.2.2
    exact (hb'.symm.mul_right hc'.symm).mul_left ((support _ hb hwb).mul_right (support _ hc hwc))
  · intro b
    exact map_one _
  · intro t a _ p hp hwb hwc
    obtain ⟨hb,hc⟩ := mem_product.mp (mem_filter.mp hp).1
    have hb' := ((mem_shell Q.posP.le).mp hb).2.2
    have hc' := ((mem_shell Q.posP.le).mp hc).2.2
    rw [kummerProductValue x B π S ht hb'.1 hc'.1 (mem_filter.mp hp).2
      (hb'.2.mul_left hc'.2) (profile _ hb _ hc hwb hwc), map_mul, map_mul]
    rfl

end Masullo.QRH.MeanSquare.General
