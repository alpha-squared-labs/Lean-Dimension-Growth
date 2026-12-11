/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilModifiedCoverClosure
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilResolvedPlaneScheme

/-! The hyperplane at infinity on an actual standard projective chart
over the coefficient ring, including its scheme-theoretic ideal. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open Stacks.AlgebraicGeometry.ProjPolyChart Stacks.SectionsToProjectiveSpace
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] projectiveSpaceAtUniverse AffineSpace

variable (n : ℕ) (i : Fin (n+1)) {σ : Type} (e : σ ≃ {j : Fin (n+1) // j ≠ i})

private theorem projectiveBoundaryIntegral (s : σ) :
    (projectiveSpaceOver.affineChartAtUniverse n i e) ⁻¹ᵁ
      Proj.basicOpen (coordGrading n) (X (e s).val) = PrimeSpectrum.basicOpen (X s : MvPolynomial σ (ULift ℤ)) := by
  let G := coordGrading n
  let φ := projectiveSpaceOver.chartRingHom n i e
  have factor : projectiveSpaceOver.affineChartAtUniverse n i e = Spec.map (CommRingCat.ofHom φ) ≫
      Proj.awayι G (X i) (X_mem_one _ _ i) one_pos := by
    simp only [projectiveSpaceOver.affineChartAtUniverse,projectiveSpaceOver.chartIsoBasicOpen,Iso.trans_hom,asIso_hom,
      Category.assoc,Proj.awayι,Iso.symm_hom]
    rfl
  rw [factor]
  change Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ (Proj.awayι G (X i) _ _ ⁻¹ᵁ Proj.basicOpen G (X (e s).val)) = _
  rw [Proj.awayι_preimage_basicOpen G (X_mem_one _ _ i) one_pos (X_mem_one _ _ (e s).val) one_pos,SpecMap_preimage_basicOpen]
  apply congrArg PrimeSpectrum.basicOpen
  apply (projectiveSpaceOver.chartRingEquiv n i e).injective
  change (projectiveSpaceOver.chartRingEquiv n i e) ((projectiveSpaceOver.chartRingEquiv n i e).symm _) = _
  rw [RingEquiv.apply_symm_apply]
  change Away.isLocalizationElem _ _ = chartEquiv _ n i (rename e (X s))
  rw [rename_X,chartEquiv_apply,chartHom_X]
  simp [Away.isLocalizationElem,chartCoord]

/-- Original spatial and root projective coordinates use this chart over
an arbitrary affine coefficient ring. -/
abbrev affineProjectiveCoordinates (R : Type) [CommRing R] :=
  (AffineSpace.SpecIso σ (CommRingCat.of R)).inv ≫
    projectiveSpaceOver.affineChart n i e (Spec (CommRingCat.of R))

theorem projectiveBoundaryBasicOpen (R : Type) [CommRing R] (s : σ) :
    (affineProjectiveCoordinates n i e R) ⁻¹ᵁ projectiveSpaceOver.standardChart n (Spec (.of R)) (e s).val =
      PrimeSpectrum.basicOpen (X s : MvPolynomial σ R) := by
  let c := AffineSpace.SpecIso σ (CommRingCat.of R)
  let a := projectiveSpaceOver.affineChart n i e (Spec (CommRingCat.of R))
  let p := projectiveSpaceOver.toIntegralAtUniverse n (Spec (CommRingCat.of R))
  let U := Proj.basicOpen (coordGrading n) (X (e s).val)
  have comm := projectiveSpaceOver.affineChart_toIntegralAtUniverse n i e (Spec (.of R))
  change (c.inv ≫ a ≫ p) ⁻¹ᵁ U = _
  rw [comm]
  change (c.inv ≫ AffineSpace.toSpecMvPoly σ _) ⁻¹ᵁ ((projectiveSpaceOver.affineChartAtUniverse n i e) ⁻¹ᵁ U) = _
  rw [show (projectiveSpaceOver.affineChartAtUniverse n i e) ⁻¹ᵁ U = _ from projectiveBoundaryIntegral n i e s]
  rw [← basicOpen_eq_of_affine (R := .of (MvPolynomial σ (ULift ℤ))) (X s),Scheme.preimage_basicOpen_top]
  change (Spec (.of (MvPolynomial σ R))).basicOpen (c.inv.appTop (AffineSpace.coord (Spec (.of R)) s)) = _
  rw [AffineSpace.SpecIso_inv_appTop_coord,basicOpen_eq_of_affine]

private theorem openRadicalPull {X Y : Scheme.{0}} (u : X ⟶ Y) [IsOpenImmersion u] (J : Y.IdealSheafData) :
    J.radical.comap u = (J.comap u).radical := by
  ext V : 2
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,Scheme.IdealSheafData.radical_ideal,
    Ideal.comap_radical,Scheme.IdealSheafData.radical_ideal,Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]

private theorem principalMarkReduced {A : Type} [CommRing A] [IsDomain A] {x : A} (pr : Prime x) :
    (affineBoundaryIdeal (Ideal.span {x})).radical = affineBoundaryIdeal (Ideal.span {x}) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.IdealSheafData.radical_ideal,affineBoundaryIdeal_top]
  let γ := (Scheme.ΓSpecIso (.of A)).inv
  have bij := ConcreteCategory.bijective_of_isIso γ
  have ker : RingHom.ker γ.hom = ⊥ := (RingHom.injective_iff_ker_eq_bot γ.hom).mp bij.1
  have prime := Ideal.isPrime_span_singleton_of_prime pr
  exact (Ideal.map_radical_of_surjective bij.2 (show RingHom.ker γ.hom ≤ Ideal.span {x} by rw [ker]; exact bot_le)).symm.trans
    (congrArg (Ideal.map γ.hom) prime.isRadical.radical)

/-- The pullback of the reduced boundary of an open is the displayed
prime equation whenever its complement on an affine open chart is D(x). -/
theorem openBoundaryPrime {A : Type} [CommRing A] [IsDomain A] {Y : Scheme.{0}}
    (U : Y.Opens) (u : Spec (.of A) ⟶ Y) [IsOpenImmersion u] {x : A} (pr : Prime x)
    (coordinate : u ⁻¹ᵁ U = PrimeSpectrum.basicOpen x) :
    (Scheme.IdealSheafData.vanishingIdeal U.compl).comap u = affineBoundaryIdeal (Ideal.span {x}) := by
  let I := Scheme.IdealSheafData.vanishingIdeal U.compl
  let J := affineBoundaryIdeal (Ideal.span {x})
  have reduced : I.radical = I := Scheme.IdealSheafData.vanishingIdeal_support.symm
  have support : (I.comap u).support = J.support := by
    apply SetLike.coe_injective
    rw [Scheme.IdealSheafData.support_comap,affineBoundaryIdeal_support,PrimeSpectrum.zeroLocus_span]
    change ((u ⁻¹ᵁ U).carrier)ᶜ = _
    rw [coordinate]
    exact (congrArg (fun t : Set (PrimeSpectrum A) ↦ tᶜ) (PrimeSpectrum.basicOpen_eq_zeroLocus_compl x)).trans (compl_compl _)
  change I.comap u = J
  calc
    I.comap u = (I.comap u).radical := ((openRadicalPull u I).symm.trans (congrArg (fun K ↦ Scheme.IdealSheafData.comap K u) reduced)).symm
    _ = J.radical := by rw [← Scheme.IdealSheafData.vanishingIdeal_support, support,Scheme.IdealSheafData.vanishingIdeal_support]
    _ = J := principalMarkReduced pr

/-- The reduced hyperplane at infinity in the universal projective
ambient pulls back scheme-theoretically to the single coordinate xₛ. -/
theorem projectiveBoundaryIdeal (R : Type) [CommRing R] [IsDomain R] (s : σ) :
    (Scheme.IdealSheafData.vanishingIdeal ((projectiveSpaceOver.standardChart n (Spec (.of R)) (e s).val).compl)).comap
      (affineProjectiveCoordinates n i e R) = affineBoundaryIdeal (Ideal.span {(X s : MvPolynomial σ R)}) := by
  have : IsOpenImmersion (affineProjectiveCoordinates n i e R) := inferInstanceAs (IsOpenImmersion
    ((AffineSpace.SpecIso σ (.of R)).inv ≫ projectiveSpaceOver.affineChart n i e (Spec (.of R))))
  exact openBoundaryPrime _ _ prime_X (projectiveBoundaryBasicOpen n i e R s)

end DimensionGrowth.WeilDeformation
