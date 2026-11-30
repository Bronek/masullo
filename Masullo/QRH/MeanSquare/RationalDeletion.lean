import Masullo.QRH.MeanSquare.RationalCharacter

/-! # Deleting finitely many primes from the radicands of the rational family -/

open NumberField Ideal
open scoped NumberTheorySymbols

namespace Masullo.QRH.MeanSquare.Rational

private def part (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℕ :=
  (n.factorization.filter P).prod (· ^ ·)

private lemma filter_le (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    n.factorization.filter P ≤ n.factorization := by
  intro p
  simp only [Finsupp.filter_apply]
  split <;> simp

private lemma part_dvd (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : part P n ∣ n :=
  Nat.prod_pow_dvd_of_le_factorization (filter_le P n)

private lemma part_mul (P : ℕ → Prop) [DecidablePred P] {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    part P (m * n) = part P m * part P n := by
  simp only [part, Nat.factorization_mul hm hn, Finsupp.filter_add]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private lemma factor_part (P : ℕ → Prop) [DecidablePred P] (n p : ℕ) :
    (part P n).factorization p = if P p then n.factorization p else 0 := by
  rw [part, Nat.factorization_prod_pow_eq_self_of_le_factorization (filter_le P n),
    Finsupp.filter_apply]

/-- The factor supported on primes dividing D. -/
abbrev smooth (D : ℕ) := part (· ∣ D)

/-- Remove all prime powers supported on the prime divisors of D. -/
def rough (D : ℕ) := part (fun p => ¬ p ∣ D)

theorem split_parts (D : ℕ) {n : ℕ} (hn : n ≠ 0) : smooth D n * rough D n = n := by
  rw [rough, smooth, part, part, ← Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _), Finsupp.filter_add_filter_not, Nat.prod_factorization_pow_eq_self hn]

private lemma part_ne {P : ℕ → Prop} [DecidablePred P] {n : ℕ} (hn : n ≠ 0) : part P n ≠ 0 :=
  fun h => hn (zero_dvd_iff.mp (h ▸ part_dvd P n))

theorem rough_coprime (D : ℕ) {n : ℕ} (hn : n ≠ 0) : (rough D n).Coprime D := by
  apply Nat.coprime_of_dvd
  intro p hp hr hd
  have h := (hp.dvd_iff_one_le_factorization (part_ne hn)).mp hr
  simp [factor_part, hd] at h

private lemma smooth_succ (D : ℕ) {n : ℕ} (hn : n ≠ 0) : (smooth D n).Coprime (D+1) := by
  apply Nat.coprime_of_dvd
  intro p hp hs hd
  have h := (hp.dvd_iff_one_le_factorization (part_ne hn)).mp hs
  by_cases h' : p ∣ D
  · exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (Nat.coprime_self_add_right.mpr
      (Nat.coprime_one_right D)) h' hd)
  · simp [factor_part, h'] at h

private lemma smooth_dvd {D n : ℕ} (hD : D ≠ 0) (hn : Squarefree n) : smooth D n ∣ D := by
  rw [← Nat.factorization_prime_le_iff_dvd (part_ne hn.ne_zero) hD]
  intro p hp
  rw [factor_part]
  split_ifs with h
  · exact ((Nat.squarefree_iff_factorization_le_one hn.ne_zero).mp hn p).trans
      ((hp.dvd_iff_one_le_factorization hD).mp h)
  · exact Nat.zero_le _

private abbrev Colour (D : ℕ) := (ZMod (D+1))ˣ × (ZMod D)ˣ

private def colour (D n : ℕ) : Colour D :=
  if hn : n = 0 then 1 else
    (ZMod.unitOfCoprime _ (smooth_succ D hn), ZMod.unitOfCoprime _ (rough_coprime D hn))

private lemma colour_mul (D : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    colour D (m*n) = colour D m * colour D n := by
  simp only [colour, dite_eq_right hm, dite_eq_right hn, dite_eq_right (mul_ne_zero hm hn)]
  apply Prod.ext <;> apply Units.ext <;> simp [smooth, rough, part_mul _ hm hn]

private lemma colour_one (D : ℕ) : colour D 1 = 1 := by
  simpa using (mul_left_cancel (a := colour D 1) (b := (1 : Colour D)) (c := colour D 1)
    (by simpa using colour_mul D (m := 1) (n := 1) one_ne_zero one_ne_zero)).symm

private def small {D : ℕ} (u : Colour D) : ℕ := (u.1.val).val
private def residue {D : ℕ} (u : Colour D) : ℕ := (u.2.val).val

private lemma small_colour {D n : ℕ} (hD : D ≠ 0) (hn : Squarefree n) :
    small (colour D n) = smooth D n := by
  have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hD) (smooth_dvd hD hn)
  simp [small, colour, hn.ne_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (show smooth D n < D+1 by omega)]

private lemma residue_colour {D n : ℕ} [NeZero D] (hn : n ≠ 0) :
    residue (colour D n) ≡ rough D n [MOD D] := by
  simp [residue, colour, hn, ZMod.val_natCast, Nat.ModEq]

private def rawSign {D : ℕ} (u v : Colour D) : ℤ :=
  (if residue u % 4 = 3 ∧ residue v % 4 = 3 then -1 else 1) *
    jacobiSym (residue u) (small v) * jacobiSym (residue v) (small u)

private lemma jacobi_congr {m n d : ℕ} (h : m ≡ n [MOD d]) : jacobiSym m d = jacobiSym n d := by
  apply jacobiSym.mod_left'
  exact_mod_cast (show m % d = n % d from h)

private lemma jacobi_sq {a b : ℕ} (h : a.Coprime b) : jacobiSym a b ^ 2 = 1 :=
  jacobiSym.sq_one (by simpa using h.gcd_eq_one)

private theorem deletion_reciprocity {D a b : ℕ} [NeZero D] (h4 : 4 ∣ D)
    (ha : Squarefree a) (hb : Squarefree b) (hao : Odd a) (hbo : Odd b) :
    let s := rawSign (colour D a) (colour D b)
    s ^ 2 = 1 ∧ jacobiSym (rough D a) b = jacobiSym (rough D b) a * s := by
  have hD := NeZero.ne D
  have ra := residue_colour (D := D) ha.ne_zero
  have rb := residue_colour (D := D) hb.ne_zero
  have hao' : Odd (rough D a) := hao.of_dvd_nat (part_dvd (fun p => ¬ p ∣ D) a)
  have hbo' : Odd (rough D b) := hbo.of_dvd_nat (part_dvd (fun p => ¬ p ∣ D) b)
  have h1 := jacobi_sq ((rough_coprime D ha.ne_zero).of_dvd_right (smooth_dvd hD hb))
  have h2 := jacobi_sq ((rough_coprime D hb.ne_zero).of_dvd_right (smooth_dvd hD ha))
  have qr := jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hao') (Nat.odd_iff.mp hbo')
  have decomp (i j : ℕ) (hj : j ≠ 0) : jacobiSym i j =
      jacobiSym i (smooth D j) * jacobiSym i (rough D j) := by
    let : NeZero (smooth D j) := ⟨part_ne hj⟩
    let : NeZero (rough D j) := ⟨part_ne hj⟩
    conv_lhs => rw [← split_parts D hj, jacobiSym.mul_right]
  dsimp only
  simp only [rawSign, small_colour hD ha, small_colour hD hb,
    show residue (colour D a) % 4 = _ from ra.of_dvd h4,
    show residue (colour D b) % 4 = _ from rb.of_dvd h4,
    jacobi_congr (ra.of_dvd (smooth_dvd hD hb)), jacobi_congr (rb.of_dvd (smooth_dvd hD ha))]
  rw [decomp _ b hb.ne_zero, decomp _ a ha.ne_zero]
  by_cases h : rough D a % 4 = 3 ∧ rough D b % 4 = 3
  · simp only [ite_eq_left h] at qr ⊢
    constructor
    · simp [mul_pow, h1, h2]
    · rw [← qr]
      linear_combination (jacobiSym (rough D a) (smooth D b) * jacobiSym (rough D b) (rough D a)) * h2
  · simp only [ite_eq_right h] at qr ⊢
    constructor
    · simp [mul_pow, h1, h2]
    · rw [← qr]
      linear_combination -(jacobiSym (rough D a) (smooth D b) * jacobiSym (rough D b) (rough D a)) * h2

/-- A realization remembers equality of the primitive characters on repeated radicands. -/
def RealizesRadicands (r : ℕ → ℕ) : Prop :=
  ∃ χ : RatIdeal → RatIdeal →*₀ ℂ,
    IsQuadraticHeckeFamily (ideal 4) χ (fun b => ideal (discriminant (r (absNorm b)))) ∧
    (∀ b, Squarefree b → IsCoprime b (ideal 4) → ∀ a, Odd (absNorm a) →
      χ b a = (jacobiSym (r (absNorm b)) (absNorm a) : ℤ)) ∧
    ∀ b d, r (absNorm b) = r (absNorm d) → χ b = χ d

private theorem realizes_of_sign (kr : PrimitiveKroneckerCharacters) {D : ℕ} [NeZero D]
    (h4 : 4 ∣ D) (r : ℕ → ℕ) (hr : ∀ n, Squarefree n → Odd n → Odd (r n) ∧ Squarefree (r n))
    (hfixed : ∀ n, smooth D n = 1 → r n = rough D n) (raw : Colour D → Colour D → ℤ)
    (hrec : ∀ {a b : ℕ}, Squarefree a → Squarefree b → Odd a → Odd b → a.Coprime b →
      (raw (colour D a) (colour D b))^2 = 1 ∧
      jacobiSym (r a) b = jacobiSym (r b) a * raw (colour D a) (colour D b)) :
    RealizesRadicands r := by
  classical
  obtain ⟨κ, hκ⟩ := kr
  let χ (b : RatIdeal) := κ (r (absNorm b))
  have ht (b : RatIdeal) (hb : Squarefree b) (hc : IsCoprime b (ideal 4)) :=
    hκ (r (absNorm b)) (hr _ (norm_squarefree.mp hb) (odd_norm hc)).1
      (hr _ (norm_squarefree.mp hb) (odd_norm hc)).2
  refine ⟨χ, ⟨fun b hb hc => ⟨(ht b hb hc).1, (ht b hb hc).2.1⟩, ?_⟩,
    fun b hb hc => (ht b hb hc).2.2.1, fun _ _ he => congrArg κ he⟩
  let sign (u v : Colour D) : ℂ := if (raw u v)^2 = 1 then (raw u v : ℤ) else 1
  refine ⟨Colour D, inferInstance, inferInstance, fun a => colour D (absNorm a), sign,
    by simpa using colour_one D, ?_, ?_, ?_⟩
  · intro a b ha hb _ _
    dsimp only
    rw [map_mul]
    exact colour_mul D (absNorm_eq_zero_iff.not.mpr ha) (absNorm_eq_zero_iff.not.mpr hb)
  · intro u v
    dsimp [sign]
    split_ifs with h
    · exact_mod_cast h
    · norm_num
  intro a b ha hca hb hcb hab
  have hsa := norm_squarefree.mp ha
  have hsb := norm_squarefree.mp hb
  have hoa := odd_norm hca
  have hob := odd_norm hcb
  have hcop := norm_coprime.mp hab
  constructor
  · obtain ⟨hs, he⟩ := hrec hsa hsb hoa hob hcop
    change κ _ b = κ _ a * sign _ _
    rw [(ht a ha hca).2.2.1 _ hob, (ht b hb hcb).2.2.1 _ hoa]
    simp only [sign, hs, ite_true]
    exact_mod_cast he
  intro he
  change colour D (absNorm a) = colour D (absNorm b) at he
  have hs : smooth D (absNorm a) = smooth D (absNorm b) := by
    rw [← small_colour (NeZero.ne D) hsa, ← small_colour (NeZero.ne D) hsb, he]
  have hs1 := Nat.eq_one_of_dvd_coprimes hcop (part_dvd (· ∣ D) (absNorm a))
    (hs ▸ part_dvd (· ∣ D) (absNorm b) : smooth D (absNorm a) ∣ absNorm b)
  have hra : rough D (absNorm a) = absNorm a := by simpa [hs1] using split_parts D hsa.ne_zero
  have hrb : rough D (absNorm b) = absNorm b := by
    simpa [← hs, hs1] using split_parts D hsb.ne_zero
  have hm : absNorm a % 4 = absNorm b % 4 := by
    have e := ((residue_colour (D := D) hsa.ne_zero).symm.trans
      (he ▸ residue_colour (D := D) hsb.ne_zero)).of_dvd h4
    simpa [Nat.ModEq, hra, hrb] using e
  have hprod := hκ (absNorm a * absNorm b) (hoa.mul hob) ((Nat.squarefree_mul hcop).mpr ⟨hsa, hsb⟩)
  have hm1 : (absNorm a * absNorm b) % 4 = 1 := by
    rw [Nat.mul_mod, hm]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hob) with h | h <;> rw [h]
  refine ⟨κ (absNorm a * absNorm b), ?_, ?_⟩
  · have h := hprod.1
    rw [discriminant, ite_eq_left hm1, ← map_mul, ideal_norm] at h
    simpa only [map_mul] using h
  · intro d hd _ hda hdb
    dsimp only [χ]
    dsimp only at hda hdb
    have ra := (hfixed _ hs1).trans hra
    have rb := (hfixed _ (hs ▸ hs1)).trans hrb
    rw [ra] at hda
    rw [rb] at hdb
    rw [ra, rb]
    exact (hκ _ hoa hsa).2.2.2 _ hob hsb hcop hm _ hd hda hdb

/-- The deletion family has the positive Kronecker character of the rough part as its
column. Its reciprocity group records the smooth part modulo D+1 and the rough part
modulo D. On squarefree indices the first residue recovers the smooth part exactly. -/
theorem deletionFamily (kr : PrimitiveKroneckerCharacters) (D : ℕ) [NeZero D] (h4 : 4 ∣ D) :
    ∃ χ : RatIdeal → RatIdeal →*₀ ℂ,
      IsQuadraticHeckeFamily (ideal 4) χ (fun b => ideal (discriminant (rough D (absNorm b)))) ∧
      ∀ b, Squarefree b → IsCoprime b (ideal 4) → ∀ a, Odd (absNorm a) →
        χ b a = (jacobiSym (rough D (absNorm b)) (absNorm a) : ℤ) := by
  obtain ⟨χ, hχ, he, _⟩ := realizes_of_sign kr h4 (rough D)
    (fun n hn ho => ⟨ho.of_dvd_nat (part_dvd _ n), hn.squarefree_of_dvd (part_dvd _ n)⟩)
    (fun _ _ => rfl) rawSign (fun ha hb hoa hob _ => deletion_reciprocity h4 ha hb hoa hob)
  exact ⟨χ, hχ, he⟩

theorem rough_eq_self_of_coprime {D n : ℕ} (hD : D ≠ 0) (hn : Squarefree n)
    (hc : n.Coprime D) : rough D n = n := by
  have hs := Nat.eq_one_of_dvd_coprimes hc (part_dvd (· ∣ D) n) (smooth_dvd hD hn)
  simpa [hs] using split_parts D hn.ne_zero

theorem rough_eq_one_of_dvd {D n : ℕ} (hn : n ≠ 0) (h : n ∣ D) : rough D n = 1 :=
  (rough_coprime D hn).eq_one_of_dvd ((part_dvd _ n).trans h)

/-- The conductor of every deleted column divides four times its index. -/
theorem deletionConductor_dvd (D n : ℕ) : discriminant (rough D n) ∣ 4*n := by
  have h : rough D n ∣ n := part_dvd _ _
  unfold discriminant
  split
  · exact h.trans (dvd_mul_left _ _)
  · exact Nat.mul_dvd_mul_left _ h

/-- The deleted radicand is multiplicative even when the two nonzero indices share primes. -/
theorem rough_mul (D : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    rough D (m*n) = rough D m * rough D n := part_mul _ hm hn

theorem rough_dvd (D n : ℕ) : rough D n ∣ n := part_dvd _ _
theorem smooth_dvd_index (D n : ℕ) : smooth D n ∣ n := part_dvd _ _

/-- Reindex the prime factors of an odd squarefree P by a map on its divisors.
The factor prime to 4P is retained. -/
def modifiedRadicand (P : ℕ) (F : ℕ → ℕ) (n : ℕ) :=
  F (smooth (4*P) n) * rough (4*P) n

theorem smooth_dvd_of_odd {P n : ℕ} (hP : P ≠ 0) (hn : Squarefree n) (ho : Odd n) :
    smooth (4*P) n ∣ P := by
  have hs := smooth_dvd (mul_ne_zero (by decide : (4 : ℕ) ≠ 0) hP) hn
  have hc : n.Coprime 4 := (Nat.coprime_two_right.mpr ho).pow_right 2
  exact (hc.of_dvd_left (part_dvd _ n)).dvd_of_dvd_mul_left hs

theorem smooth_eq_self_of_dvd {D n : ℕ} (hn : n ≠ 0) (hd : n ∣ D) : smooth D n = n := by
  simpa [rough_eq_one_of_dvd hn hd] using split_parts D hn

private def extra {D : ℕ} (F : ℕ → ℕ) (u v : Colour D) : ℤ :=
  let k := F (small u)
  jacobiSym k ((small v * residue v) % (4*k))

/-- The common verification for finite prime modifications. On disjoint divisors
of P the two modified symbols must vanish simultaneously. The fibre of a colour
fixes the smooth part, so the equal-class conductor calculation is unchanged. -/
theorem finiteModificationFamily (kr : PrimitiveKroneckerCharacters) {P : ℕ}
    (hP : Squarefree P) (hPo : Odd P) (F : ℕ → ℕ) (h1 : F 1 = 1)
    (hF : ∀ s, s ∣ P → F s ∣ P)
    (hsym : ∀ s v, s ∣ P → v ∣ P → s.Coprime v → ((F s).Coprime v ↔ (F v).Coprime s)) :
    RealizesRadicands (modifiedRadicand P F) := by
  let D := 4*P
  let : NeZero D := ⟨mul_ne_zero (by decide) hP.ne_zero⟩
  have h4 : 4 ∣ D := dvd_mul_right .. 
  have hsm {n : ℕ} (hn : Squarefree n) (ho : Odd n) : smooth D n ∣ P :=
    smooth_dvd_of_odd hP.ne_zero hn ho
  have hcop {n s : ℕ} (hn : n ≠ 0) (hs : s ∣ P) : s.Coprime (rough D n) :=
    ((rough_coprime D hn).of_dvd_right (hs.trans (dvd_mul_left ..))).symm
  let raw (u v : Colour D) :=
    if extra F u v = 0 then 1 else rawSign u v * extra F u v * extra F v u
  refine realizes_of_sign kr h4 (modifiedRadicand P F) ?_ ?_ raw ?_
  · intro n hn ho
    have hd := hF _ (hsm hn ho)
    exact ⟨(hPo.of_dvd_nat hd).mul (ho.of_dvd_nat (part_dvd _ n)),
      (Nat.squarefree_mul (hcop hn.ne_zero hd)).mpr
        ⟨hP.squarefree_of_dvd hd, hn.squarefree_of_dvd (part_dvd _ n)⟩⟩
  · intro n hn
    simp only [modifiedRadicand, show smooth (4*P) n = 1 from hn, h1, one_mul]
    rfl
  intro a b ha hb hoa hob hab
  have hex {i j : ℕ} (hi : Squarefree i) (hoi : Odd i) (hj : Squarefree j) (hoj : Odd j) :
      extra F (colour D i) (colour D j) = jacobiSym (F (smooth D i)) j := by
    have hd : 4 * F (smooth D i) ∣ D := Nat.mul_dvd_mul_left 4 (hF _ (hsm hi hoi))
    have hmod := ((residue_colour (D := D) hj.ne_zero).mul_left (smooth D j)).of_dvd hd
    rw [split_parts D hj.ne_zero] at hmod
    simp only [extra, small_colour (NeZero.ne D) hi, small_colour (NeZero.ne D) hj]
    rw [show (smooth D j * residue (colour D j)) % _ = _ from hmod]
    exact (jacobiSym.mod_right' _ hoj).symm
  have hciff {i j : ℕ} (hi : Squarefree i) (hoi : Odd i) (hj : Squarefree j) :
      (F (smooth D i)).Coprime j ↔ (F (smooth D i)).Coprime (smooth D j) := by
    calc _ ↔ (F (smooth D i)).Coprime (smooth D j * rough D j) := by rw [split_parts D hj.ne_zero]
         _ ↔ _ := by rw [Nat.coprime_mul_iff_right, and_iff_left (hcop hj.ne_zero (hF _ (hsm hi hoi)))]
  have hsym' := (hciff ha hoa hb).trans ((hsym _ _ (hsm ha hoa) (hsm hb hob)
    ((hab.of_dvd_left (part_dvd _ a)).of_dvd_right (part_dvd _ b))).trans (hciff hb hob ha).symm)
  have hr := deletion_reciprocity h4 ha hb hoa hob
  simp only [raw, hex ha hoa hb hob, hex hb hob ha hoa, modifiedRadicand, Nat.cast_mul, jacobiSym.mul_left]
  change _ ∧ jacobiSym (F (smooth D a)) b * jacobiSym (rough D a) b =
    (jacobiSym (F (smooth D b)) a * jacobiSym (rough D b) a) * _
  by_cases h : (F (smooth D a)).Coprime b
  · have hsq := jacobi_sq h
    have hsq' := jacobi_sq (hsym'.mp h)
    have hn : jacobiSym (F (smooth D a)) b ≠ 0 := by intro he; simp [he] at hsq
    simp only [ite_eq_right hn, mul_pow, hr.1, hsq, hsq', one_mul, true_and]
    rw [hr.2]
    linear_combination -(jacobiSym (F (smooth D a)) b * jacobiSym (rough D b) a *
      rawSign (colour D a) (colour D b)) * hsq'
  · have hz {k n : ℕ} (hn : n ≠ 0) (hc : ¬ k.Coprime n) : jacobiSym k n = 0 :=
      jacobiSym.eq_zero_iff.mpr ⟨hn, by simpa [Nat.Coprime] using hc⟩
    simp [hz hb.ne_zero h, hz ha.ne_zero (hsym'.not.mp h)]

end Masullo.QRH.MeanSquare.Rational
