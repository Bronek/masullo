import Mathlib

/-! # Finiteness of square classes in characteristic-zero local fields -/

noncomputable section

open Filter Set Metric
open scoped Topology

namespace Masullo.QRH.MeanSquare.General

variable (F : Type*) [NontriviallyNormedField F] [ProperSpace F] [CharZero F]

/-- The nonzero squares form an open subgroup, and every square class meets a
compact annulus. This applies at dyadic places as well. -/
theorem finiteSquareClasses : Finite (Units.ModPow F 2) := by
  classical
  let U (v : Fˣ) : Set F := (fun x : F => (v:F)*x^2) '' ({0} : Set F)ᶜ
  have hopen (v : Fˣ) : IsOpen (U v) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := hx
    have hd := (hasStrictDerivAt_pow 2 x).const_mul (v:F)
    have hn : (v:F) * ((2:F) * x^(2-1)) ≠ 0 := by simp [hx0]
    rw [← hd.map_nhds_eq hn]
    rw [Filter.mem_map]
    exact Filter.mem_of_superset (isOpen_compl_singleton.mem_nhds hx) (subset_preimage_image _ _)
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm F
  have hc0 : c ≠ 0 := fun e => by simp [e] at hc; linarith
  have hc2 : 1 < ‖c^2‖ := by rw [norm_pow]; nlinarith
  let A : Set F := closedBall 0 1 ∩ {x : F | 1/‖c^2‖ ≤ ‖x‖}
  have hA : IsCompact A := (isCompact_closedBall (0:F) 1).inter_right
    (isClosed_le continuous_const continuous_norm)
  obtain ⟨T, hT⟩ := hA.elim_finite_subcover U hopen (by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro e
      have h := hx.2
      simp only [e, norm_zero, mem_ofPred_eq] at h
      linarith [one_div_pos.mpr (show 0 < ‖c^2‖ by linarith)]
    exact mem_iUnion.mpr ⟨Units.mk0 x hx0, 1, one_ne_zero, by simp⟩)
  apply Finite.of_surjective (fun v : T => ((v.val : Fˣ) : Units.ModPow F 2))
  intro q
  induction q using QuotientGroup.induction_on with
  | _ u =>
    obtain ⟨n, -, hlt, hle, -⟩ := rescale_to_shell_zpow hc2 zero_lt_one u.ne_zero
    let y : F := (c^2)^n * (u:F)
    have hy : y ∈ A := ⟨by simpa [y, dist_zero_right] using hlt.le, hle⟩
    obtain ⟨v, hv⟩ := mem_iUnion.mp (hT hy)
    obtain ⟨hvT, x, hx, hxy⟩ := mem_iUnion.mp hv
    refine ⟨⟨v,hvT⟩, Eq.symm (Units.ModPow.mk_eq_mk_iff_exists_eq_mul_pow.mpr ?_)⟩
    refine ⟨x / c^n, ?_⟩
    change (v:F)*x^2 = (c^2)^n * (u:F) at hxy
    rw [sq c, mul_zpow, ← sq] at hxy
    field_simp [zpow_ne_zero n hc0]
    linear_combination -hxy

/-- The reciprocity profile on a finite set of local fields has finitely many values. -/
theorem finiteSquareClassProfiles {ι : Type*} (S : Finset ι) (K : ι → Type*)
    [∀ i, NontriviallyNormedField (K i)] [∀ i, ProperSpace (K i)] [∀ i, CharZero (K i)] :
    Finite ((v : S) → Units.ModPow (K v) 2) := by
  let (v : S) : Finite (Units.ModPow (K v) 2) := finiteSquareClasses (K v)
  exact Pi.finite

open NumberField IsDedekindDomain HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]

/-- Reduction from global integers onto the residue field of the completion at a finite
place. Approximate first by a field element and then by an integer, to precision one. -/
theorem finitePlaceResidueSurjective (v : HeightOneSpectrum (𝓞 K)) :
    Function.Surjective ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K))) := by
  let ι := algebraMap K (v.adicCompletion K)
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨b, hb⟩ := Metric.denseRange_iff.mp (v.denseRange_algebraMap K)
    (x : v.adicCompletion K) 1 zero_lt_one
  rw [dist_comm, dist_eq_norm] at hb
  have hb' : Valued.v (ι b - x) < 1 := Valued.toNormedField.norm_lt_one_iff.mp hb
  have hi (a : K) : Valued.v (ι a) = v.valuation K a := adicCompletion.valued_coe K v a
  have hb₁ : v.valuation K b ≤ 1 := by
    rw [← hi, ← sub_add_cancel (ι b) (x : v.adicCompletion K)]
    exact (Valued.v.map_add _ _).trans (max_le hb'.le x.property)
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hb₁ 1
  refine ⟨a, Ideal.Quotient.eq.mpr ?_⟩
  change ¬IsUnit (algebraMap (𝓞 K) (v.adicCompletionIntegers K) a - x)
  rw [adicCompletionIntegers.isUnit_iff_valued_eq_one]
  apply ne_of_lt
  change Valued.v (ι (algebraMap (𝓞 K) K a) - x) < 1
  rw [← sub_add_sub_cancel (ι (algebraMap (𝓞 K) K a)) (ι b) (x : v.adicCompletion K)]
  apply (Valued.v.map_add _ _).trans_lt
  apply max_lt _ hb'
  rwa [← map_sub, hi]

/-- The residue field of the completion at a finite place is finite. -/
theorem finiteAdicResidueField (v : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  let A := v.adicCompletionIntegers K
  let φ := (IsLocalRing.residue A).comp (algebraMap (𝓞 K) A)
  have hker : v.asIdeal ≤ RingHom.ker φ := by
    intro a ha
    change IsLocalRing.residue A _ = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    change ¬IsUnit (algebraMap (𝓞 K) (v.adicCompletionIntegers K) a)
    rw [adicCompletionIntegers.isUnit_iff_valued_eq_one]
    apply ne_of_lt
    change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a)) < 1
    calc _ = v.valuation K (algebraMap (𝓞 K) K a) := adicCompletion.valued_coe K v _
         _ = v.intValuation a := valuation_of_algebraMap _ _
         _ < 1 := (v.intValuation_lt_one_iff_mem _).mpr ha
  have : Finite ((𝓞 K) ⧸ RingHom.ker φ) :=
    Ring.HasFiniteQuotients.finiteQuotient (fun he => v.ne_bot (le_bot_iff.mp (he ▸ hker)))
  exact Finite.of_equiv _
    (RingHom.quotientKerEquivOfSurjective (finitePlaceResidueSurjective v)).toEquiv

/-- The actual local square-class group at every finite prime of a number field is finite. -/
theorem finiteAdicSquareClasses (v : HeightOneSpectrum (𝓞 K)) :
    Finite (Units.ModPow (v.adicCompletion K) 2) := by
  have hF := finiteAdicResidueField (K := K) v
  let : NontriviallyNormedField (v.adicCompletion K) := Valued.toNontriviallyNormedField _ (WithZero (Multiplicative ℤ))
  let : ProperSpace (v.adicCompletion K) :=
    Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.mpr
      ⟨inferInstance, (inferInstance : IsDiscreteValuationRing (v.adicCompletionIntegers K)), hF⟩
  let : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  exact finiteSquareClasses _

/-- Finiteness of the reciprocity group `𝒱_S` of §2 for the given number field and finite set. -/
theorem finiteAdicProfiles (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finite ((v : S) → Units.ModPow (v.val.adicCompletion K) 2) := by
  let (v : S) : Finite (Units.ModPow (v.val.adicCompletion K) 2) := finiteAdicSquareClasses (K := K) v.val
  exact Pi.finite

end Masullo.QRH.MeanSquare.General
