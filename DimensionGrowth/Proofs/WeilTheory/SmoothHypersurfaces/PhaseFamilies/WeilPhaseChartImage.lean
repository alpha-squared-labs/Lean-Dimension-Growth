/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilAffinePivotTransition

/-! Scheme-theoretic image of a closed affine phase equation in an open
chart, pulled back to any flat chart whose overlap is principal. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A]

abbrev localizedClosureIdeal (J : Ideal A) (a : A) :=
  let π := Ideal.Quotient.mk J
  RingHom.ker ((algebraMap (A ⧸ J) (Localization.Away (π a))).comp π)

theorem quotientAfterLocalization (J : Ideal A) (a : A) :
    let locMap := algebraMap A (Localization.Away a)
    RingHom.ker ((Ideal.Quotient.mk (J.map locMap)).comp locMap) = localizedClosureIdeal J a := by
  intro locMap
  let π := Ideal.Quotient.mk J
  ext t
  change Ideal.Quotient.mk (J.map locMap) (locMap t) = 0 ↔ algebraMap (A ⧸ J) (Localization.Away (π a)) (π t) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem,IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers a),
    IsLocalization.map_eq_zero_iff (Submonoid.powers (π a))]
  constructor
  · rintro ⟨_,⟨k,rfl⟩,ht⟩
    refine ⟨⟨(π a)^k,⟨k,rfl⟩⟩,?_⟩
    change (π a)^k * π t = 0
    rw [← map_pow,← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
  · rintro ⟨⟨_,⟨k,rfl⟩⟩,h⟩
    refine ⟨a^k,⟨k,rfl⟩,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    simpa only [map_mul,map_pow] using h

/-- The affine equation on the overlap computes exactly the kernel
sheaf on the whole chart. The overlap and the transition map are tested
as morphisms to the actual ambient. -/
theorem phaseChartImageIdeal {Y V Z : Scheme.{0}} (o : V ⟶ Y) [IsOpenImmersion o]
    (i : Z ⟶ V) [IsClosedImmersion i] [QuasiCompact (i ≫ o)] (s : Spec (.of A) ⟶ Y) [Flat s]
    (a : A) (v : Spec (.of (Localization.Away a)) ⟶ V)
    (range : s ⁻¹ᵁ o.opensRange = PrimeSpectrum.basicOpen a)
    (commute : v ≫ o = Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))) ≫ s)
    (J : Ideal A) (eqn : i.ker.comap v = affineBoundaryIdeal (J.map (algebraMap A (Localization.Away a)))) :
    (i ≫ o).ker.comap s = affineBoundaryIdeal (localizedClosureIdeal J a) := by
  let L := Localization.Away a
  let locMap := algebraMap A L
  let l := Spec.map (CommRingCat.ofHom locMap)
  let π := Ideal.Quotient.mk (J.map locMap)
  let j := Spec.map (CommRingCat.ofHom π)
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have sq := (IsOpenImmersion.isPullback v l o s commute.symm (range.trans (Scheme.Hom.opensRange_localizationAway (R := .of A) a).symm)).flip
  have k : i.ker.comap v = j.ker := by rw [eqn,affineBoundaryIdeal_ker,Ideal.mk_ker]
  have le : i.ker ≤ (j ≫ v).ker := by rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.le_map_iff_comap_le,k]
  let h := IsClosedImmersion.lift i (j ≫ v) le
  have ks := isPullback_of_isClosedImmersion j i h v (IsClosedImmersion.lift_fac _ _ _).symm k
  have compare : (j ≫ l).ker = (i ≫ o).ker.comap s := by
    rw [← (ks.paste_horiz sq).flip.isoPullback_hom_snd,Scheme.Hom.ker_comp_of_isIso,ker_pullback_snd_eq_comap]
  rw [← compare]
  change (Spec.map (CommRingCat.ofHom π) ≫ Spec.map (CommRingCat.ofHom locMap)).ker = _
  rw [← Spec.map_comp]
  change (Spec.map (CommRingCat.ofHom (π.comp locMap))).ker = _
  rw [affineBoundaryIdeal_ker,show RingHom.ker (π.comp locMap) = _ from quotientAfterLocalization J a]

end DimensionGrowth.WeilDeformation
