/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineOrientationCoefficients
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveTopCohomologyCoinvariants
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineConstantCompactSupport

/-! Frobenius on the geometric orientation of the affine line, for arbitrary
finite constant modules annihilated by an integer invertible on the line. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.ArtinSchreier
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable (L : Type) [Field L] [Fintype L] (Ω : Type) [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
    (j : CompactificationOf (Over.mk (affineLineStructureMap L)))
    (p b : ℕ) [Fact p.Prime] [CharP L p] (card : Fintype.card L = p^b)
local notation "lineScheme" => Spec (.of (Polynomial L))
local notation "line" => affineLineStructureMap L
local notation "H" R:arg => compactSupportSheafCohomology R (line) j Ω 2
local notation "Fr" R:arg => compactSupportSheafFrobenius R (line) j Ω p b card 2

/-- A constant finite module on the affine line acquires the scalar
cardinality of the base field on its second compact cohomology. -/
theorem affineOrientation_zmodFrobenius (m : ℕ) [NeZero m] (hm : IsUnit (m : Ω))
    (M : ModuleCat.{1} (ZMod m)) [Finite M] :
    (Fr (ZMod m)).app ((affineLineConstantSheaf L (ZMod m)).obj M) =
      Fintype.card L • 𝟙 _ := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed L
  let B := BigEtaleSite.ofSet ({lineScheme} : Set Scheme.{0})
  let U := specObject (Polynomial L) B (schemeSizeBelow_spec_polynomial L B)
  let x := Stacks.EtaleCohomology.affineLineOrigin L
  have : ConnectedSpace U.obj := inferInstanceAs (ConnectedSpace (lineScheme))
  have : IsCurve L (line) := isCurve_specPolynomial L
  have : LocallyOfFiniteType (line) := locallyOfFiniteType_specPolynomial L
  have : Algebra.Smooth L (Polynomial L) := {}
  have : Smooth (line) := smooth_Spec_map_algebraMap L (Polynomial L)
  let e := affineLineBaseChangeIso L Ω ≪≫ (affineLineIsoAffineSpace Ω).symm
  have : ConnectedSpace ↥(pullback (line) (specAlgebraMap L Ω)) :=
    (Scheme.homeoOfIso e).symm.surjective.connectedSpace (Scheme.homeoOfIso e).symm.continuous
  have gi := geometricallyIrreducible_of_connectedSpace_pullback_isAlgClosure Ω (line) inferInstance
  have onto := surjective_etaleFundamentalGroupMap_isAlgClosed L Ω (line) x
  obtain ⟨g,hg⟩ := onto ((finiteFieldFrobenius p b card (x.map (line)))⁻¹)
  let χ : EtaleFundamentalGroup U.obj x →* (ZMod m)ˣ := 1
  let P := characterTwistContinuousModule (ZMod m) χ (isOpen_ker_one _) M
  have triv (h : EtaleFundamentalGroup U.obj x) : P.obj.obj.obj.ρ h = 1 := by
    apply CategoryTheory.End.ext
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun v ↦ (one_smul (ZMod m) v)
  obtain ⟨θ,act⟩ := exists_addEquiv_compactSupportSheafCohomology_two_lisseEtaleSheaf_of_trivial
    B U (line) j Ω m p b card x onto P (fun h _ ↦ triv h) hm gi g hg
  let F := (lisseEtaleSheaf B U x (ZMod m)).obj P
  obtain ⟨c⟩ := nonempty_lisseEtaleSheaf_iso_constantSheaf_of_trivial B U x (ZMod m) P triv
  have scalar (v : (H (ZMod m)).obj F) : ((Fr (ZMod m)).app F) v = Fintype.card L • v := by
    apply θ.injective
    rw [act, map_nsmul, triv g, card]
    rfl
  let h := (H (ZMod m)).mapIso c
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨v,rfl⟩ := h.toLinearEquiv.surjective y
  have sq := ConcreteCategory.congr_hom ((Fr (ZMod m)).naturality c.hom) v
  exact sq.trans ((congrArg h.hom (scalar v)).trans (map_nsmul h.hom.hom _ _))


omit [IsAlgClosure L Ω] in
/-- The comparison used for a change of the common coefficient ring
intertwines the geometric Frobenius on a sheaf placed in degree zero. -/
theorem compactSheafRestriction_frobenius {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
    (F : EtaleModules.{0,0} S (lineScheme)) (i : ℤ) :
    let e := compactSupportSheafCohomologyRestrictScalarsIso ρ (line) j Ω F i
    (ModuleCat.restrictScalars.{1} ρ).map ((compactSupportSheafFrobenius S (line) j Ω p b card i).app F) ≫ e.hom =
      e.hom ≫ (compactSupportSheafFrobenius R (line) j Ω p b card i).app
        ((etaleModuleRestrictScalars ρ (lineScheme)).obj F) := by
  let K := (sheafSingleComplex S).obj F
  let t := ObjectProperty.isoMk (P := CochainComplex.plus (EtaleModules.{0,0} R (lineScheme)))
    (X := (etaleModuleRestrictScalars ρ (lineScheme)).mapCochainComplexPlus.obj K)
    (Y := (sheafSingleComplex R).obj ((etaleModuleRestrictScalars ρ (lineScheme)).obj F))
    ((HomologicalComplex.singleMapHomologicalComplex (etaleModuleRestrictScalars ρ (lineScheme))
      (ComplexShape.up ℤ) 0).app F)
  let e := compactSupportFrobeniusCohomologyGroupRestrictScalarsIso ρ (line) j Ω K i
  let H₀ := DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} R) i
  let C := compactSupportFrobeniusFunctor.{0,0} R (line) j Ω
  let φ := Functor.whiskerRight (canonicalCompactSupportFrobeniusNatTrans.{0,0} R (line) j Ω p b card) H₀
  have h₁ : (ModuleCat.restrictScalars.{1} ρ).map
      ((compactSupportSheafFrobenius S (line) j Ω p b card i).app F) ≫ e.hom = e.hom ≫ φ.app _ :=
    restrictScalars_canonicalCompactSupportFrobeniusGroup ρ (line) j Ω p b card K i
  have h₂ := φ.naturality t.hom
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (C ⋙ H₀).map t.hom) h₁)).trans
    ((Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) h₂.symm).trans (Category.assoc _ _ _).symm))

private theorem scalar_iff_of_iso {R : Type} [CommRing R] {A B : ModuleCat.{1} R} (e : A ≅ B)
    (a : A ⟶ A) (b : B ⟶ B) (comm : a ≫ e.hom = e.hom ≫ b) (q : ℕ) :
    a = q • 𝟙 _ ↔ b = q • 𝟙 _ := by
  constructor
  · intro h
    apply (cancel_epi e.hom).mp
    rw [← comm, h, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]
  · intro h
    apply (cancel_mono e.hom).mp
    rw [comm, h, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

omit [IsAlgClosure L Ω] in
/-- Restricting a constant module along any coefficient map preserves and
reflects the scalar Frobenius identity. -/
theorem affineOrientation_restrict_scalar_iff {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
    (M : ModuleCat.{1} S) (q : ℕ) :
    (Fr S).app ((affineLineConstantSheaf L S).obj M) = q • 𝟙 _ ↔
    (Fr R).app ((affineLineConstantSheaf L R).obj ((ModuleCat.restrictScalars ρ).obj M)) = q • 𝟙 _ := by
  let F := (affineLineConstantSheaf L S).obj M
  let a := (Fr S).app F
  let res := ModuleCat.restrictScalars.{1} ρ
  have lift : a = q • 𝟙 _ ↔ res.map a = q • 𝟙 _ := by
    rw [← res.map_id, ← Functor.map_nsmul]
    exact ⟨congrArg res.map, fun h ↦ res.map_injective h⟩
  let e := compactSupportSheafCohomologyRestrictScalarsIso ρ (line) j Ω F 2
  let t := affineConstantSheafRestriction L ρ M
  exact lift.trans ((scalar_iff_of_iso e _ _ (compactSheafRestriction_frobenius L Ω j p b card ρ F 2) q).trans
    (scalar_iff_of_iso ((H R).mapIso t) _ _ ((Fr R).naturality t.hom).symm q))

end DimensionGrowth.BettiPhaseGraph
