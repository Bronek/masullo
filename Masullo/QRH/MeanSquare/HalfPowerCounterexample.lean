import Masullo.QRH.MeanSquare.OrderFamily
import Masullo.QRH.MeanSquare.General.KummerFamily
import Masullo.QRH.MeanSquare.General.RowEnlargement
import Masullo.QRH.MeanSquare.RationalLowerSupport

/-! # The Gaussian counterexample to GL Corollary 1.2 and Remark 3 -/

noncomputable section
open Classical Ideal NumberField Finset Filter IsDedekindDomain
namespace Masullo.QRH.MeanSquare.HalfPower
open Comparison General

variable {K : Type} [Field K] [NumberField K]
local notation "I" => Ideal (𝓞 K)
local notation "Char" => I →*₀ ℂ

/-- Failure at ε = 1/4 for every proposed constant, on equal real cutoffs. -/
def FailsQuarterSieve (c : I) (H : I → I → ℂ) : Prop :=
  ∀ C : ℝ, ∃ X : ℝ, 1 ≤ X ∧ ¬ SieveBound (sieveIdeals c X) (sieveIdeals c X) H
    (C * (X*X)^(1/4 : ℝ) * (X+X))

/-- At X = t⁸, each of the two disjoint prime intervals supplies at least
t⁷/448 indices. Their product grows faster than the proposed O(t¹²) bound. -/
private theorem many_primes {c : I} (count : ShortIntervalPrimes c) :
    ∀ᶠ t : ℝ in atTop, ∀ (y : ℝ), y ∈ Set.Icc (t^8/4) (t^8/2) → ∃ P : Finset I,
      (∀ p ∈ P, Prime p ∧ IsCoprime p c ∧ y < absNorm p ∧ (absNorm p : ℝ) ≤ 4/3*y) ∧
      t^7 / 448 ≤ P.card := by
  obtain ⟨T,hT⟩ := count
  have lim : Tendsto (fun t : ℝ => t^8 / 4) atTop atTop :=
    (tendsto_pow_atTop (by decide)).atTop_div_const (by norm_num)
  filter_upwards [lim.eventually_ge_atTop (max T 2), eventually_gt_atTop (1 : ℝ)] with t ht ht₁
  intro y hy
  obtain ⟨P,hP,hcard⟩ := hT y ((le_max_left ..).trans (ht.trans hy.1))
  refine ⟨P, fun p hp => ⟨Ideal.prime_of_isPrime (hP p hp).2.1 (hP p hp).1.isPrime,
    (hP p hp).2.2⟩, le_trans ?_ hcard⟩
  have hy₁ : 1 < y := by linarith [le_max_right T 2, hy.1]
  have hl : Real.log y ≤ 8*t := calc
    _ ≤ Real.log (t^8) := Real.log_le_log (by linarith) (by linarith [hy.2, hy.1])
    _ ≤ _ := by rw [Real.log_pow]; norm_num; linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < t)]
  rw [le_div_iff₀ (mul_pos (by norm_num) (Real.log_pos hy₁))]
  nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ t^7 by positivity), hy.1]

/-- Two disjoint prime intervals avoid even the diagonal zeros of the pointwise
power. The exponent 1/4 suffices to refute a bound claimed for every ε > 0. -/
theorem no_sieve_of_common_prime_rows {c : I} (count : ShortIntervalPrimes c)
    {H : I → I → ℂ} (v : I → ℂ)
    (rows : ∀ a b, Prime a → Prime b → IsCoprime a c → IsCoprime b c → a ≠ b → H a b = v a)
    (unit : ∀ a, Prime a → IsCoprime a c → ‖v a‖ = 1) (C : ℝ) :
    ∃ X : ℝ, 1 ≤ X ∧ ¬ SieveBound (sieveIdeals c X) (sieveIdeals c X) H
      (C * (X*X)^(1/4 : ℝ) * (X+X)) := by
  obtain ⟨t, ht, ht₁, htC⟩ := ((many_primes count).and
    ((eventually_gt_atTop (2 : ℝ)).and (eventually_gt_atTop (401408*C)))).exists
  have hX : 1 ≤ t^8 := one_le_pow₀ (by linarith)
  obtain ⟨R,hR,cR⟩ := ht (t^8/4) ⟨le_rfl,by linarith⟩
  obtain ⟨S,hS,cS⟩ := ht (t^8/2) ⟨by linarith,le_rfl⟩
  refine ⟨t^8,hX,?_⟩
  intro bound
  have sub {F : Finset I} {y : ℝ} (hy : y ≤ t^8/2)
      (h : ∀ p ∈ F, Prime p ∧ IsCoprime p c ∧ y < absNorm p ∧ (absNorm p : ℝ) ≤ 4/3*y) :
      F ⊆ sieveIdeals c (t^8) := fun p hp => (mem_cutoff (by positivity)).mpr
    ⟨by linarith [(h p hp).2.2.2], (h p hp).1.irreducible.squarefree,(h p hp).2.1⟩
  have hn : S.Nonempty := card_pos.mp (by exact_mod_cast (lt_of_lt_of_le (by positivity) cS : (0:ℝ) < S.card))
  have hb := Rational.repeatedColumn_bound (bound.restrict (sub (by linarith) hR) (sub le_rfl hS)) hn v
    (fun a ha b hb => rows _ _ (hR a ha).1 (hS b hb).1 (hR a ha).2.1 (hS b hb).2.1
      (by rintro rfl; linarith [(hR a ha).2.2.2,(hS a hb).2.2.1]))
    (fun a ha => unit _ (hR a ha).1 (hR a ha).2.1)
  have hp : (t^8*t^8)^(1/4 : ℝ) = t^4 := by
    rw [show t^8*t^8 = (t^4)^4 by ring, ← Real.rpow_natCast_mul (by positivity : 0 ≤ t^4)]
    norm_num
  rw [hp] at hb
  have le := (mul_le_mul cR cS (by positivity) (by positivity)).trans hb
  have hn' : t^12 * t^2 ≤ t^12 * (401408*C) := by linarith only [le]
  have := (le_of_mul_le_mul_left hn' (by positivity : 0 < t^12))
  nlinarith

theorem exists_equal_prime_colours {c : I} (count : ShortIntervalPrimes c)
    {G : Type} [Finite G] (cl : I → G) :
    ∃ a b : I, Prime a ∧ Good c a ∧ Good c b ∧ IsCoprime a b ∧ cl a = cl b := by
  let := Fintype.ofFinite G
  obtain ⟨t,ht,ht₁,htg⟩ := ((many_primes count).and ((eventually_gt_atTop (2 : ℝ)).and
    (eventually_gt_atTop (448 * (Fintype.card G : ℝ))))).exists
  obtain ⟨P,hP,hcard⟩ := ht (t^8/2) ⟨by nlinarith [show 0 ≤ t^8 by positivity], le_rfl⟩
  have hlt : (univ : Finset G).card < P.card := by
    rw [card_univ]
    exact_mod_cast (show (Fintype.card G : ℝ) < P.card by
      linarith [le_self_pow₀ (by linarith : 1 ≤ t) (by decide : 7 ≠ 0)])
  obtain ⟨a,ha,b,hb,hab,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := cl) (fun _ _ => mem_univ _)
  have pa := (hP a ha).1
  have pb := (hP b hb).1
  have cp := coprime_of_relPrime (pa.irreducible.isRelPrime_iff_not_dvd.mpr
    (fun d => hab (associated_iff_eq.mp ((pa.dvd_prime_iff_associated pb).mp d))))
  exact ⟨a,b,pa,⟨pa.irreducible.squarefree,(hP a ha).2.1⟩,
    ⟨pb.irreducible.squarefree,(hP b hb).2.1⟩,cp,he⟩

/-- No finite colouring can give the principal columns their required primitive
quotients. Two distinct primes in a single colour suffice. -/
theorem principal_not_quadratic {c : I} (count : ShortIntervalPrimes c) :
    ¬ IsQuadraticHeckeFamily c (fun _ => (1 : Char)) (fun _ => 1) := by
  rintro ⟨_,G,_,_,cl,_,_,_,_,law⟩
  obtain ⟨a,b,pa,ha,hb,cp,he⟩ := exists_equal_prime_colours count cl
  obtain ⟨δ,hδ,hval⟩ := (law a b ha.1 ha.2 hb.1 hb.2 cp).2 he
  have eq := hδ.2 1 (one_dvd _) 1 primitive_one.1 (fun d hd hdf => by
    rw [hval d hd hdf (isCoprime_one_right) (isCoprime_one_right)]
    simp [MonoidWithZeroHom.one_apply_of_ne_zero hd])
  exact pa.not_isUnit (isUnit_of_mul_isUnit_left (eq ▸ isUnit_one))

local notation "Gaussian" => CyclotomicField 4 ℚ

/-- A single quadratic Kummer family over ℚ(i) meets Definition 1 at n = 4.
Its primitive squares are principal and both conventions for the sieve fail.
The modulus is the radical of the fixed bad places. The prime-row lower bound is
[§2, (C2)](../../../docs/gl-sieve/cor12.md#eq-c2). -/
theorem gaussianCounterexample (S : Finset (HeightOneSpectrum (𝓞 Gaussian)))
    (x : Ideal (𝓞 Gaussian) → Gaussianˣ) (B : SquarePairings Gaussian)
    (π : ∀ v : HeightOneSpectrum (𝓞 Gaussian), (v.adicCompletion Gaussian)ˣ)
    (ht : KummerTameConductor S x B.local) (recip : KummerReciprocity x B π S)
    (ray : KummerRayRealisation x B π S) (count : ShortIntervalPrimes (badRadical S)) :
    let c := badRadical S
    let χ := kummerIdealCharacter x B π
    let f := kummerConductor x B.local
    IsOrderHeckeFamily 4 c χ f ∧ IsPrimitiveHalfPower 2 c χ f (fun _ => 1) (fun _ => 1) ∧
    ¬ IsQuadraticHeckeFamily c (fun _ => 1) (fun _ => 1) ∧
    FailsQuarterSieve c (fun a _ => (1 : Ideal (𝓞 Gaussian) →*₀ ℂ) a) ∧
    FailsQuarterSieve c (fun a b => χ b a ^ 2) := by
  dsimp only
  let : IsCyclotomicExtension {4} ℚ Gaussian := CyclotomicField.isCyclotomicExtension 4 ℚ
  have law := kummerDefinitionOne x B π S ht recip ray
  refine ⟨law.order_four ⟨_, IsCyclotomicExtension.zeta_spec 4 ℚ Gaussian⟩, ?_,
    principal_not_quadratic count, ?_⟩
  · intro b hb
    exact ⟨primitive_one, one_dvd _, fun a ha haf =>
      (MonoidWithZeroHom.one_apply_of_ne_zero ha).trans ((law.1 b hb.1 hb.2).2 a ha haf).symm⟩
  · constructor
    · exact no_sieve_of_common_prime_rows count (fun _ => 1)
        (fun _ _ pa _ _ _ _ => MonoidWithZeroHom.one_apply_of_ne_zero pa.ne_zero) (by simp)
    · apply no_sieve_of_common_prime_rows count (fun _ => 1) _ (by simp)
      intro a b pa pb hac hbc hab
      rw [kummerIdealCharacter_eq_good x B π S ht pb.irreducible.squarefree hbc (Or.inl hac)]
      exact (goodIdealCharacter_prime x B π pa).2
        (fun d => hab ((prime_dvd_prime_iff_eq pa pb).mp d))

end Masullo.QRH.MeanSquare.HalfPower
