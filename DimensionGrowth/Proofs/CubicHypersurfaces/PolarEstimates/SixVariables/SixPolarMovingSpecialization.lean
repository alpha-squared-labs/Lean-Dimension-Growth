/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarMovingSection
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarPlanePairSpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarGeometricResidueDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryProjective
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.ResidueCubicQuotient

/-! The original cubic and its selected ten-variable section specialize at
the same prime. Their equal effective ranks recover an actual surjection
from the original residue coordinates onto that very section. -/

public noncomputable section
open Module MvPolynomial NumberField
namespace DimensionGrowth.SixPolarBinaryModel

theorem movingReductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    MovingReductionCertificate K n := by
  obtain ⟨D,original⟩ := normalPresentation_reductionCertificate K n 4 6
  obtain ⟨d,sectionCert⟩ := geometricPlanePair_specialization K
  refine ⟨D+d,3,?_⟩
  intro F T two hom width g geo moved
  obtain ⟨rank,a,geoS,rankS,marked⟩ := moving_coordinateSection geo moved
  let S := killCompl a.injective F
  have restrictMap {l : Type} [Field l] (ρ : 𝓞 K →+* l) :
      map ρ S = killCompl a.injective (map ρ F) := (killCompl_map a.injective ρ F).symm
  rw [←restrictMap (algebraMap (𝓞 K) K)] at geoS rankS marked
  have homS : S.IsHomogeneous 3 := IsHomogeneous.of_map RingOfIntegers.coe_injective geoS.1
  have widthS (s) : integralWidth (S.coeff s : K) T := by
    rw [show S=killCompl a.injective F from rfl,coeff_killCompl]; exact width _
  obtain ⟨M,L,onto,present,_⟩ := moved
  obtain ⟨u,nu,hu,keeps⟩ := original F T two hom width geo M ⟨L,onto,present⟩
  obtain ⟨v,nv,hv,flags⟩ := sectionCert S T two homS widthS geoS marked
  refine ⟨u*v,mul_ne_zero nu nv,?_,?_⟩
  · rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,pow_add]
    exact mul_le_mul hu hv (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  intro l _ _ ρ char unit
  rw [map_mul,mul_ne_zero_iff] at unit
  obtain ⟨geo',rank',_⟩ := keeps l ρ unit.1
  obtain ⟨_,sectionRank,pair⟩ := flags l ρ unit.2
  have odd : (2:l) ≠ 0 := Ring.two_ne_zero (by omega)
  let : NeZero (2:Alg l) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap l (Alg l))).mpr odd⟩
  obtain ⟨G,Q,J,inv,eq,_⟩ := residueCubic_effectiveQuotient char geo' (rank'.trans rank)
  have full : effective (killCompl a.injective (map ρ F))=10 := by rw [←restrictMap];exact sectionRank.trans rankS
  obtain ⟨P,ontoP,eqP⟩ := effectiveSection_quotient Q (fun y ↦ ⟨J y,inv y⟩) eq a full
  rw [←restrictMap] at eqP
  obtain ⟨R,E,ind,surR,eqR,flagsR⟩ := geometricPlanePair_residuePlanePair pair
  exact ⟨geo',R.comp P,E,ind,surR.comp ontoP,eqP.trans (by rw [eqR,linearPullback_comp_apply]),flagsR⟩

/-- After specializing the actual pair and descending its common flag, only
the finite-field row estimate in ten effective coordinates is needed. -/
theorem geometricSingularPlane_of_binaryRows (ground : Claim.descendedSingularPlane)
    (estimate : BinaryCorrelationEstimate) : Claim.geometricSingularPlane :=
  geometricSingularPlane_of_rows_certificates estimate ground movingReductionCertificate

/-- The geometric singular plane bound over any fixed number field follows from the descended case
and the top-degree twist estimate over the original field. -/
theorem geometricSingularPlane_of_topDegreeTwists (ground : Claim.descendedSingularPlane)
    (top : Claim.topDegreeTwists) : Claim.geometricSingularPlane :=
  geometricSingularPlane_of_binaryRows ground (binaryCorrelationEstimate_of_topDegreeTwists top)

end DimensionGrowth.SixPolarBinaryModel
