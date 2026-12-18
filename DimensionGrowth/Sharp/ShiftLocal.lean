/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarArithmeticRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarDisplacementStrata
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagPrimeBoxes
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarPointwiseRows
public import DimensionGrowth.Sharp.ShiftPointwise
public import DimensionGrowth.Sharp.ShiftArithmetic
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FourPolarPointwiseRows. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpShift

theorem localTable (cuts : Claim.codimFourShifts) (pointwise : Pointwise) :
    Table true := by
  intro K _ _ n b A hn ambient ao _prev
  obtain ⟨U,W,B₁,localBound⟩ := pointwise K n b A hn ambient ao
  obtain ⟨C,hC,B₂,counts⟩ := fourPolarGeometricSets_shiftCount cuts K n b hn ambient
  obtain ⟨B₃,chooseSmall⟩ := positiveFlag_smallPrime K n A
  obtain ⟨u,hu,cap⟩ := constant_times_power_bound A (19/25)
  obtain ⟨d,certificate⟩ := cubicGeometry_reductionCertificate K n
  refine ⟨max C U,W+u*d,max (max B₁ B₂) (max 2 B₃),?_⟩
  intro B high F f L geo cod vertexDim free coeff
  obtain ⟨⟨h₁,h₂⟩,big,h₃⟩ := (max_le_iff.mp high).imp max_le_iff.mp max_le_iff.mp
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lo : 1≤L := Real.one_le_rpow bo (by norm_num)
  obtain ⟨z,nz,height,estimate⟩ := localBound B h₁ F geo cod vertexDim free coeff
  obtain ⟨I,small,_,_⟩ := chooseSmall B h₃ F geo coeff
  have scale : 2≤B^u := big.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le bo hu)
  have width (j) (hj : j∈F.support) : integralWidth (F.coeff j:K) (B^u) := by
    have mem : j∈f.support := by simpa only [f,support_map_of_injective F RingOfIntegers.coe_injective] using hj
    have atB : integralWidth (F.coeff j:K) (A*B^(19/25:ℝ)) := by simpa only [f,coeff_map] using coeff j mem
    exact ⟨atB.1,fun p ↦ (atB.2 p).trans (cap B big)⟩
  obtain ⟨t,nt,st,keep⟩ := certificate F (B^u) scale
    (IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1).totalDegree_le width
  right
  refine ⟨I,small,z*t,mul_ne_zero nz nt,?_,?_⟩
  · rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,Real.rpow_add bp,Real.rpow_mul_natCast bp.le]
    exact mul_le_mul height st (Nat.cast_nonneg _) (Real.rpow_nonneg bp.le _)
  intro J large prime distinct allowed
  let : J.IsMaximal := large.2.1.isMaximal large.1
  let _ := Ideal.Quotient.field J
  let ρ := Ideal.Quotient.mk J
  let G := map ρ F
  let φ := (algebraMap (𝓞 K ⧸ J) (Alg (𝓞 K ⧸ J))).comp ρ
  change geoForm 3 G → polarDisplacementSpecializes (geometric f) (geometric G) → _
  intro reduced strata
  have preserve := keep (𝓞 K ⧸ J) ρ (fun zero ↦ allowed (J.mul_mem_left z (Ideal.Quotient.eq_zero_iff_mem.mp zero)))
  have active := estimate I J small large prime distinct (fun hit ↦ allowed (J.mul_mem_right t hit))
    reduced strata preserve.1 preserve.2
  let support (i : Fin 4) := {h∈shiftPool (K:=K) n I B |
    geomGrid (fourPolarGeometricSets (geometric G) b i) (ρ ∘ h)}
  let paid := fourPolarArithmeticShifts F I J B b φ
  let amplitude (i : Fin 4) := B^((n:ℝ)-(![16/5,3,13/5,11/5,2]:Vec ℝ 5) i.castSucc+0)
  let groups (i : Fin 4) := {h | (h∈support i ∨ h∈paid i ∨ h ∈ failed F I J B) ∧ |corr F J B h|≤U*amplitude i}
  refine ⟨groups,?_,?_⟩
  · intro h pool nonzero rank
    obtain ⟨i,geometricOrPaid,bound⟩ := active h pool nonzero rank
    exact ⟨i,geometricOrPaid.imp_left (fun hx ↦ ⟨pool,hx⟩),bound⟩
  intro i
  let j := (![0,1,3,5]:Vec ℕ 4) i
  have size := counts B h₂ I J small large distinct F geo cod vertexDim reduced.2.ne_zero
    (reduced.1.map _).totalDegree_le strata preserve.2 i
  have included : (groups i \ failed F I J B) \ paid i ⊆ support i := fun _ hx ↦ hx.1.1.1.resolve_right fun h ↦ h.elim hx.2 hx.1.2
  have fit : j≤n := by fin_cases i <;> simp [j] <;> omega
  have weight : (j:ℝ)=(![0,1,3,5,6]:Vec ℝ 5) i.castSucc := by fin_cases i <;> norm_num [j,Fin.castSucc]
  constructor
  · apply (size.subset included).weaken
    have compare : L^(n-j)≤L^((n:ℝ)-(j:ℝ)+0) := by
      rw [←Real.rpow_natCast,Nat.cast_sub fit]
      exact Real.rpow_le_rpow_of_exponent_le lo (by linarith)
    rw [←weight]
    exact mul_le_mul (le_max_left ..) compare (pow_nonneg (zero_le_one.trans lo) _)
      ((zero_le_one.trans hC).trans (le_max_left ..))
  · intro h hh
    exact hh.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg bp.le _))


theorem retained (lattice : Claim.latticeMinima) (boxes : Claim.boxesAndGrid)
    (localRowsIn : Table true) : Table false := by
  intro K _ _ n b A hn ambient ao prev
  obtain ⟨T,trueT⟩ := passingShifts K n b hn ambient prev
  obtain ⟨R,rp,trueR⟩ := rankTwoPassed lattice boxes K n hn A ao
  obtain ⟨U,W,B₀,localRows⟩ := localRowsIn K n b A hn ambient ao prev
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
  · left
    rw [add_zero]
    exact direct.weaken (mul_le_mul_of_nonneg_right rc (Real.rpow_nonneg bp.le _))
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
  let exponent (i : Fin 4) := (n:ℝ)-(![0,1,3,5,6]:Vec ℝ 5) i.castSucc+0
  have counts (i : Fin 4) : CardBound (paid i) (D*L^(exponent i)) := by
    fin_cases i
    · change CardBound ∅ _
      exact ⟨Set.finite_empty,by rw [Set.ncard_empty,Nat.cast_zero]; positivity⟩
    · change CardBound ∅ _
      exact ⟨Set.finite_empty,by rw [Set.ncard_empty,Nat.cast_zero]; positivity⟩
    · change CardBound _ (D*L^((n:ℝ)-3+0))
      rw [add_zero]
      exact (trueT F B geo cod vertex bo I small J _ ψ ker).weaken
        (mul_le_mul_of_nonneg_right td (Real.rpow_nonneg lp.le _))
    · have compare : L^(n-5)≤L^((n:ℝ)-5+0) := by
        rw [←Real.rpow_natCast,Nat.cast_sub (by omega : 5≤n),Nat.cast_ofNat]
        exact Real.rpow_le_rpow_of_exponent_le lo (by linarith)
      exact (rank I small J _ ψ ker).weaken
        (mul_le_mul rd compare (pow_nonneg lp.le _) dn)
  refine ⟨groups,cover,?_⟩
  intro i
  have rest : CardBound ((groups i \ failed F I J B) \ paid i) (U*L^(exponent i)) := (each i).1
  have union := rest.union (counts i)
  rw [←add_mul] at union
  have cap : U+D≤C := add_le_add (le_max_right 1 U) le_rfl
  refine ⟨(union.weaken (mul_le_mul_of_nonneg_right cap (Real.rpow_nonneg lp.le _))).subset ?_,?_⟩
  · intro h inGroup
    by_cases arithmetic : h∈paid i
    · exact Or.inr arithmetic
    · exact Or.inl ⟨inGroup,arithmetic⟩
  · exact fun h hh ↦ ((each i).2 h hh).trans (mul_le_mul_of_nonneg_right uc (Real.rpow_nonneg bp.le _))

end DimensionGrowth.SharpShift
