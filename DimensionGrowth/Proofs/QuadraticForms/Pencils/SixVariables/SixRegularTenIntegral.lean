/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularOrdinaryAverage
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularResidueFrame
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOrdinaryPrime
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagPrimeBoxes
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! On the original ten-coordinate box the only remaining analytic input
is a uniform row table for the nonopposite scalars on eight effective
variables, with both original endpoints retained. -/

@[expose] public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SixRegular

/-- Purely finite-field, vertex-free input, with a uniform characteristic
threshold, row complexity and amplitude. Zero displacement is excluded. -/
def nonoppositeRows : Prop :=
  ∃ (d p₀ : ℕ) (C : ℝ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] (H : Poly k 8) (P : Pencil k 6),
    p₀<ringChar k → geoForm 3 H → effective H=8 → P.regular → P.minRank 3 →
    (∀ t,t≠0 → 3≤(MovingEightPair.geometricMember P t).rank) →
    (∀ x t,eval (Fin.append x t) H=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (ψ : AddChar k ℂ), ψ≠1 →
      let S := {x : Vec k 8 | (P.matrix (back (m:=6) x)).det≠0}
      fitsFifth (n:=8) (fun z ↦ if front z=0 then 0 else
        scalarPiece ψ H S (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C d

def tenIntegralBound (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ A ≥ (1:ℝ), ∃ R ≥ (1:ℝ), ∀ ε > (0:ℝ), ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, 2≤B →
    ∀ F : Poly (𝓞 K) 10, let G := map (algebraMap (𝓞 K) K) F
    geoForm 3 G → effective G=8 → geoModel (geometric G) →
    largeCoefficients G (A*B^(19/25:ℝ)) → shortFree G (R*B) → CardBound (zeroBox G B) (C*B^(8+ε))

set_option maxHeartbeats 700000 in
theorem tenIntegral_of_nonopposite (localRows : nonoppositeRows) (K : Type) [Field K] [NumberField K] :
    tenIntegralBound K := by
  obtain ⟨d,p₀,C,cp,rows⟩ := localRows
  obtain ⟨d',lift⟩ := fitsFifth_scalarPiece_surjectivePullback 8 10 d
  obtain ⟨A,ao,U,B₁,up,average⟩ := tenCoordinate_ordinary_of_nonopposite K d' C
  obtain ⟨D,certificate⟩ := framedCertificateWithGeometry K 10
  intro M mo
  refine ⟨M,mo,?_⟩
  intro ε ep
  obtain ⟨_,_,V,vp,B₂,select⟩ := MovingEightPair.ten_zeroBox_at_selectedPrime K 19 A M U (2*(D:ℝ)) ε ao mo up ep
  obtain ⟨B₃,smallPrime⟩ := positiveFlag_smallPrime K 10 M
  let space := (⊥ : Submodule K (Vec K 10))
  let cap := max 6 p₀
  let limit := max (planeHeight space) ((cap:ℝ)^(finrank ℚ K)+1)
  refine ⟨V,vp,max (max B₁ B₂) (max B₃ (max M limit)),?_⟩
  intro B high two F G geo eff model coeff free
  obtain ⟨⟨h₁,h₂⟩,h₃,hM,room⟩ := (max_le_iff.trans (and_congr max_le_iff (max_le_iff.trans (and_congr_right fun _ ↦ max_le_iff)))).mp high
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have square : 2≤B^2 := by nlinarith
  have width : M*B^(19/25:ℝ)≤B^2 := by
    rw [pow_two]
    have power := Real.rpow_le_rpow_of_exponent_le one (by norm_num : (19/25:ℝ)≤1)
    rw [Real.rpow_one] at power
    exact mul_le_mul hM power (Real.rpow_nonneg bp.le _) bp.le
  have original (d) : integralWidth (F.coeff d:K) (B^2) := by
    by_cases mem : d∈G.support
    · have hw := coeff d mem
      change integralWidth ((map (algebraMap (𝓞 K) K) F).coeff d) _ at hw
      rw [coeff_map] at hw
      exact ⟨hw.1,fun v ↦ (hw.2 v).trans width⟩
    · have zero := MvPolynomial.notMem_support_iff.mp mem
      change (map (algebraMap (𝓞 K) K) F).coeff d=0 at zero
      rw [coeff_map] at zero
      change integralWidth (algebraMap (𝓞 K) K (F.coeff d)) _
      rw [zero]
      exact ⟨isIntegral_zero,fun v ↦ by simp [finrank_pos.ne',sq_nonneg]⟩
  obtain ⟨P,has,low,reg⟩ := model
  obtain ⟨z,nz,budget,keep⟩ := certificate F (B^2) square original geo ⟨P,eff,has,low,reg⟩
  have controlled : ((Ideal.span {z}).absNorm:ℝ)≤B^(2*(D:ℝ)) := by
    simpa only [←Real.rpow_natCast B 2,←Real.rpow_mul_natCast bp.le,Nat.cast_ofNat] using budget
  have wide (a : ℝ) (ha : 1≤a) : B≤B^a := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one ha
  have plane : planeHeight space≤M*B^M := ((le_max_left ..).trans room).trans
    ((wide M mo).trans (le_mul_of_one_le_left (Real.rpow_nonneg bp.le _) mo))
  obtain ⟨I,small,_,_⟩ := smallPrime B h₃ F geo coeff
  obtain ⟨J,big,apart,avoids,_,_,finish⟩ := select B h₂ space F plane geo coeff free I small z nz controlled
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  let k := 𝓞 K ⧸ J
  let φ := Ideal.Quotient.mk J
  have char : cap<ringChar k := shiftPrime_largeCharacteristic K
    ((lt_of_lt_of_le (by linarith : (cap:ℝ)^(finrank ℚ K)<(cap:ℝ)^(finrank ℚ K)+1)
      ((le_max_right ..).trans room)).trans_le (wide _ (by norm_num))) big φ Ideal.mk_ker
  have large : 6<ringChar k := (le_max_left 6 p₀).trans_lt char
  obtain ⟨geoF,effF,pencil,H,L,S,Q,right,poly,geoH,full,rQ,lQ,allQ,value⟩ :=
    keep k φ (fun eq ↦ avoids (Ideal.Quotient.eq_zero_iff_mem.mp eq)) large
  have onto : Function.Surjective L := fun y ↦ ⟨S y,right y⟩
  let N := ((LinearMap.snd k (Vec k 6) (Vec k 2)).comp (splitEndpointCoordinates k 6 2).toLinearMap).comp L
  have ontoN : Function.Surjective N := Prod.snd_surjective.comp ((splitEndpointCoordinates k 6 2).surjective.comp onto)
  obtain ⟨⟨planeH,adm⟩,_⟩ := determinantOpen_original N ontoN Q rQ
  apply finish planeH _ adm
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nt : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  have three : 3<ringChar k := by omega
  apply average B h₁ I J small big apart F ψ nt three geoF effF pencil N ontoN Q rQ
  let O := {x : Vec k 8 | (Q.matrix (back (m:=6) x)).det≠0}
  let E := ({0} : Set (Vec k 8))
  let scales := fun (_ _ : Vec k 8) (a r : k) ↦ a*r*(a+r)≠0
  have smallRows := rows k H Q ((le_max_right 6 p₀).trans_lt char) geoH full rQ lQ allQ value ψ nt
  have total := lift k L onto ψ nt H O E scales C cp (by simpa only [E,Set.mem_singleton_iff] using smallRows)
  have vtx := surjectiveQuotient_vertex_of_effective L onto H poly effF
  rw [vtx,poly]
  have masks : L ⁻¹' O={x | (Q.matrix (N x)).det≠0} := by ext x; rfl
  simpa only [masks,E,Set.mem_singleton_iff,SetLike.mem_coe,LinearMap.mem_ker,scales] using total

end DimensionGrowth.SixRegular
