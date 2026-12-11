/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarRetainedRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankTwoPassingShifts
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Returning the arithmetically counted parts of rows three and four
to the local groups without changing the two primes or their weights. -/

public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- The local table only needs the cardinalities away from the two
arithmetic exceptions. The correlation bounds are still required at
every shift, including the exceptions. -/
theorem fourPolarRetainedRows_of_localTable (midpt : Claim.originalExceptionalDirections)
    (lattice : Claim.latticeMinima) (pair : Claim.twoShortDirections) (boxes : Claim.boxesAndGrid)
    (localTable : FourPolarRetainedTable true) : FourPolarRetainedRows := by
  intro K _ _ n b A η hn ambient ao loss
  obtain ⟨T,trueT⟩ := exceptionalT_passingShifts midpt K n b η hn ambient loss
  obtain ⟨R,rp,trueR⟩ := rankTwo_passingShifts lattice pair boxes K n hn A η ao loss
  obtain ⟨U,W,B₀,localRows⟩ := localTable K n b A η hn ambient ao loss
  let D := max (max 0 T) R
  let C := max 1 U + D
  have dn : 0≤D := (le_max_left 0 T).trans (le_max_left ..)
  have td : T≤D := (le_max_right 0 T).trans (le_max_left ..)
  have rd : R≤D := le_max_right ..
  have uc : U≤C := (le_max_right 1 U).trans (le_add_of_nonneg_right dn)
  have rc : R≤C := rd.trans (le_add_of_nonneg_left (zero_le_one.trans (le_max_left ..)))
  refine ⟨C,W,max 2 B₀,?_⟩
  intro B high F f L geo cod vertex free coeff
  obtain ⟨two,time⟩ := max_le_iff.mp high
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lo : 1≤L := Real.one_le_rpow bo (by norm_num)
  have lp := zero_lt_one.trans_le lo
  rcases trueR F B geo cod two free coeff with direct | rank
  · exact Or.inl (direct.weaken (mul_le_mul_of_nonneg_right rc (Real.rpow_nonneg bp.le _)))
  rcases localRows B time F geo cod vertex free coeff with direct | ⟨I,small,z,nz,sz,rows⟩
  · exact Or.inl (direct.weaken (mul_le_mul_of_nonneg_right uc (Real.rpow_nonneg bp.le _)))
  refine Or.inr ⟨I,small,z,nz,sz,?_⟩
  intro J big prime ne good
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let ρ := Ideal.Quotient.mk J
  let φ := algebraMap (𝓞 K ⧸ J) (Alg (𝓞 K ⧸ J))
  let ψ := φ.comp ρ
  have ker : RingHom.ker ψ=J := by
    ext x
    change φ (ρ x)=0 ↔ x∈J
    rw [map_eq_zero_iff _ φ.injective,Ideal.Quotient.eq_zero_iff_mem]
  change geoForm 3 (map ρ F) → polarDisplacementSpecializes (geometric f) (geometric (map ρ F)) → _
  intro red strata
  obtain ⟨groups,cover,each⟩ := rows J big prime ne good red strata
  let paid := fourPolarArithmeticShifts F I J B b ψ
  let exponent (i : Fin 4) := (n:ℝ)-(![0,1,3,5,6]:Vec ℝ 5) i.castSucc+η
  have counts (i : Fin 4) : CardBound (paid i) (D*L^(exponent i)) := by
    fin_cases i
    · change CardBound ∅ _
      exact ⟨Set.finite_empty,by rw [Set.ncard_empty,Nat.cast_zero]; positivity⟩
    · change CardBound ∅ _
      exact ⟨Set.finite_empty,by rw [Set.ncard_empty,Nat.cast_zero]; positivity⟩
    · exact (trueT F B geo cod vertex bo I small J _ ψ ker).weaken
        (mul_le_mul_of_nonneg_right td (Real.rpow_nonneg lp.le _))
    · have compare : L^(n-5)≤L^((n:ℝ)-5+η) := by
        rw [←Real.rpow_natCast,Nat.cast_sub (by omega : 5≤n),Nat.cast_ofNat]
        exact Real.rpow_le_rpow_of_exponent_le lo (by linarith)
      exact (rank I small J _ ψ ker).weaken
        (mul_le_mul rd compare (pow_nonneg lp.le _) dn)
  refine ⟨groups,cover,?_⟩
  intro i
  have rest : CardBound (groups i \ paid i) (U*L^(exponent i)) := (each i).1
  have union := rest.union (counts i)
  rw [←add_mul] at union
  have cap : U+D≤C := add_le_add (le_max_right 1 U) le_rfl
  refine ⟨(union.weaken (mul_le_mul_of_nonneg_right cap (Real.rpow_nonneg lp.le _))).subset ?_,?_⟩
  · intro h inGroup
    by_cases arithmetic : h∈paid i
    · exact Or.inr arithmetic
    · exact Or.inl ⟨inGroup,arithmetic⟩
  · exact fun h hh ↦ ((each i).2 h hh).trans (mul_le_mul_of_nonneg_right uc (Real.rpow_nonneg bp.le _))

end DimensionGrowth
