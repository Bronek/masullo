import Masullo.QRH.MeanSquare.General.GcdFibres
import Masullo.QRH.MeanSquare.General.KummerSummation
import Masullo.QRH.MeanSquare.SieveWeight

/-! # Off-diagonal entries of the smoothed Gram matrix at exponent two -/

noncomputable section
open Classical NumberField Ideal Finset IsDedekindDomain HeightOneSpectrum
open scoped SchwartzMap

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
local notation "NZ" => {v : 𝓘 // v ≠ 0}

def smoothedRows (s : 𝓘) (M : ℝ) : Finset 𝓘 :=
  ((idealsLe k (3*M)).erase 0).filter (IsCoprime · s)

theorem mem_smoothedRows {s a : 𝓘} {M : ℝ} (hM : 0 ≤ M) :
    a ∈ smoothedRows s M ↔ a ≠ 0 ∧ (absNorm a : ℝ) ≤ 3*M ∧ IsCoprime a s := by
  simp only [smoothedRows, mem_filter, mem_erase, mem_idealsLe (by positivity : 0 ≤ 3*M), and_assoc]

theorem shell_subset_smoothedRows (s : 𝓘) {M : ℝ} (hM : 0 ≤ M) : shell s M ⊆ smoothedRows s M := by
  intro a ha
  obtain ⟨-,h,h₁,h₂⟩ := (mem_shell hM).mp ha
  exact (mem_smoothedRows hM).mpr ⟨h₁.ne_zero,by linarith,h₂⟩

theorem tsum_smoothedRows (s : 𝓘) {M : ℝ} (hM : 0 < M) {W : 𝓢(ℝ,ℂ)} (hW : IsSieveWeight W)
    (A : 𝓘 → ℂ) :
    (∑' j : NZ, if IsCoprime j.val s then A j.val * W (absNorm j.val/M) else 0) =
      ∑ a ∈ smoothedRows s M, A a * W (absNorm a/M) := by
  let R := (smoothedRows s M).subtype (· ≠ 0)
  rw [tsum_eq_sum (s := R), ← sum_subtype_of_mem (s := smoothedRows s M) (p := (· ≠ 0))
    (fun a => A a * W (absNorm a/M)) (fun a ha => ((mem_smoothedRows hM.le).mp ha).1)]
  · apply sum_congr rfl
    intro a ha
    exact ite_eq_left (((mem_smoothedRows hM.le).mp (mem_subtype.mp ha)).2.2)
  · intro a ha
    rw [ite_eq_right_iff]
    intro hcop
    apply mul_eq_zero_of_right
    by_contra hn
    have h := (hW.2.2.2 _ hn).2
    rw [div_lt_iff₀ hM] at h
    exact ha (mem_subtype.mpr ((mem_smoothedRows hM.le).mpr ⟨a.prop,by linarith,hcop⟩))

variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)
variable (S : Finset (HeightOneSpectrum (𝓞 k)))
local notation "s₀" => badRadical S
local notation "β" => fun a b => goodIdealCharacter x B π b a

/-- On distinct columns of the same profile the Gram kernel has size
O(N^(1+η)), uniformly in the row scale M. The common factor is included in
the Möbius modulus, and the reduced conductor has norm at most 4N². -/
theorem kummerOffDiagonal {W : 𝓢(ℝ,ℂ)} (hW : IsSieveWeight W) {H : ℝ → ℂ}
    (fe : QuadraticHeckeSummation k W H) (ht : KummerTameConductor S x B.local)
    (ray : KummerRayRealisation x B π S) {η : ℝ} (hη : 0 < η) :
    ∃ T ≥ (0 : ℝ), ∀ M N : ℝ, 0 < M → 1 ≤ N → ∀ b ∈ shell s₀ N, ∀ c ∈ shell s₀ N,
      b ≠ c → (∀ v ∈ S, kummerClass x b v = kummerClass x c v) →
      ‖∑ a ∈ smoothedRows s₀ M, W (absNorm a/M)*(β a b * star (β a c))‖ ≤ T*N^η*N := by
  obtain ⟨C,hC,hpair⟩ := kummerPairSummation x B π S fe ht ray
  obtain ⟨D,hD,hdiv⟩ := card_idealDivisors_le (k := k) hη
  let SNorm : ℝ := absNorm s₀
  have hS : 0 ≤ SNorm := Nat.cast_nonneg _
  refine ⟨2*C*D*(2*SNorm)^η,by positivity,?_⟩
  intro M N hM hN b hb c hc hne hcl
  have hN₀ : 0 ≤ N := zero_le_one.trans hN
  obtain ⟨-,hbN,hbs,hbg⟩ := (mem_shell hN₀).mp hb
  obtain ⟨-,hcN,hcs,hcg⟩ := (mem_shell hN₀).mp hc
  obtain ⟨d,e,hd,he,hco⟩ := _root_.extract_gcd b c
  let g := gcd b c
  change b = g*d at hd
  change c = g*e at he
  have hds := (squarefree_mul_iff.mp (hd ▸ hbs)).2.2
  have hes := (squarefree_mul_iff.mp (he ▸ hcs)).2.2
  have hgs := hbs.squarefree_of_dvd (gcd_dvd_left b c)
  have hgood := hbg.of_isCoprime_of_dvd_left (gcd_dvd_left b c)
  have hdg := hbg.of_isCoprime_of_dvd_left (hd ▸ dvd_mul_left d g)
  have heg := hcg.of_isCoprime_of_dvd_left (he ▸ dvd_mul_left e g)
  have hde : IsCoprime d e := isCoprime_iff_gcd.mpr (by simpa using hco)
  have hn : d*e ≠ 1 := by
    intro h
    have hd₁ : d = 1 := by rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp <| isUnit_of_dvd_one (h ▸ dvd_mul_right d e)
    have he₁ : e = 1 := by rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp <| isUnit_of_dvd_one (h ▸ dvd_mul_left e d)
    exact hne (by rw [hd,he,hd₁,he₁])
  have hcl' (v) (hv : v ∈ S) := (kummerClass_mul x hgs.ne_zero hds.ne_zero v).symm.trans
    ((hd ▸ he ▸ hcl v hv).trans (kummerClass_mul x hgs.ne_zero hes.ne_zero v))
  have hm := squarefree_mul_iff.mpr ⟨hgood.symm.isRelPrime,squarefree_badRadical S,hgs⟩
  let Ψ := kummerIdealCharacter x B π (d*e)
  have ht' := (hpair hds hes hde (hdg.mul_left heg) hn (fun v hv => mul_left_cancel (hcl' v hv))
    (s₀*g) hm M hM).2
  have hsum : (∑' a : NZ, if IsCoprime a.val (s₀*g) then Ψ a.val * W (absNorm a.val/M) else 0) =
      ∑ a ∈ smoothedRows s₀ M, W (absNorm a/M) * (β a b * star (β a c)) := by
    rw [← tsum_smoothedRows s₀ hM hW (fun a => β a b * star (β a c)) |>.trans
      (sum_congr rfl (fun a _ => mul_comm _ _))]
    apply tsum_congr
    intro a
    rw [IsCoprime.mul_right_iff]
    have eq := kummerGcdProduct x B π S ht hgs.ne_zero hds hes hde (hdg.mul_left heg) a.prop
      (fun v hv => hd ▸ he ▸ hcl v hv)
    rw [← hd, ← he] at eq
    rw [eq]
    dsimp only [g]
    by_cases h₁ : IsCoprime a.val s₀ <;> by_cases h₂ : IsCoprime a.val (gcd b c) <;> simp only [h₁,h₂, ↓reduceIte, and_self, and_false, false_and, zero_mul, Ψ]
  have hdN : (absNorm d : ℝ) ≤ 2*N := (Nat.cast_le.mpr (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hbs.ne_zero))
    (map_dvd absNorm (hd ▸ dvd_mul_left d g)))).trans hbN
  have heN : (absNorm e : ℝ) ≤ 2*N := (Nat.cast_le.mpr (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hcs.ne_zero))
    (map_dvd absNorm (he ▸ dvd_mul_left e g)))).trans hcN
  have hgN : (absNorm g : ℝ) ≤ 2*N := (Nat.cast_le.mpr (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hbs.ne_zero)) (map_dvd absNorm (gcd_dvd_left b c)))).trans hbN
  have hF : √(absNorm (d*e) : ℝ) ≤ 2*N := by
    rw [Real.sqrt_le_left (by positivity),map_mul,Nat.cast_mul,sq]
    exact mul_le_mul hdN heN (by positivity) (by positivity)
  have hcount : ((idealDivisors (s₀*g)).card : ℝ) ≤ D*((2*SNorm)*N)^η := by
    apply (hdiv _ hm.ne_zero).trans
    rw [map_mul,Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ hD
    apply Real.rpow_le_rpow (by positivity) _ hη.le
    change SNorm*absNorm g ≤ 2*SNorm*N
    nlinarith [mul_le_mul_of_nonneg_left hgN hS]
  rw [← hsum]
  refine ht'.trans ?_
  calc _ ≤ D*((2*SNorm)*N)^η * (C*(2*N)) := mul_le_mul hcount
          (mul_le_mul_of_nonneg_left hF hC) (by positivity) (by positivity)
       _ = _ := by rw [Real.mul_rpow (by positivity) hN₀]; ring

end Masullo.QRH.MeanSquare.General
