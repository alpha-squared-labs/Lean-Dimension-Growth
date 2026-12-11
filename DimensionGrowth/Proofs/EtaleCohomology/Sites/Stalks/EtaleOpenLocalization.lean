/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactComponentDegree
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactBoundaryPullback

/-! Localization of a module sheaf at an open immersion on the small étale
site. The quotient of the counit is supported on the complementary closed
set, where the quotient map induces the identity under the stalk comparison. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace DimensionGrowth.EtaleCompactSections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] {R : Type} [Ring R]

set_option quotPrecheck false
local notation "Mod" => ModuleCat.{0} R
local notation "res" => (openSite j).sheafPushforwardContinuous Mod U.smallEtaleTopology X.smallEtaleTopology
local notation "adj" => extensionByZeroAdjunction (R := R) j

/-- The unit identifies a sheaf on the open with the restriction of its extension by zero. -/
theorem localizationUnitIso (F : Sheaf U.smallEtaleTopology Mod) :
    IsIso ((adj).unit.app F) := by
  have e : (adj).unit.app F = (restrictionIso j F).hom := by
    apply (sheafToPresheaf U.smallEtaleTopology Mod).map_injective
    simp only [extensionByZeroAdjunction, Functor.sheafPullbackConstruction.sheafAdjunctionContinuous,
      Adjunction.map_restrictFullyFaithful_unit_app, Adjunction.comp_unit_app,
      Functor.lanAdjunction_unit, sheafificationAdjunction_unit_app, Iso.refl_hom,
      NatTrans.id_app]
    rfl
  rw [e]
  infer_instance

/-- The counit of extension by zero, restricted to the open, is an isomorphism. -/
theorem localization_restriction_isIso (F : Sheaf X.smallEtaleTopology Mod) :
    IsIso ((res).map ((adj).counit.app F)) := by
  have := localizationUnitIso j ((res).obj F)
  have h := (adj).right_triangle_components F
  rw [IsIso.eq_inv_of_hom_inv_id h]
  infer_instance

private def localizationRestrictionStalk {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (p : Spec (.of Ω) ⟶ U) :
    res ⋙ (Scheme.pointSmallEtale p).sheafFiber ≅ (Scheme.pointSmallEtale (p ≫ j)).sheafFiber :=
  Functor.isoWhiskerRight (arithmeticPullbackOpenRestriction Mod j).symm _ ≪≫
    arithmeticPullbackStalk j Mod p

/-- At every geometric point of the open the original counit induces an isomorphism. -/
theorem localization_interior_isIso (F : Sheaf X.smallEtaleTopology Mod)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (hs : s default ∈ Set.range j) :
    IsIso ((Scheme.pointSmallEtale s).sheafFiber.map ((adj).counit.app F)) := by
  let p := liftPointToOpen j s hs
  rw [← liftPointToOpen_fac j s hs]
  change IsIso ((Scheme.pointSmallEtale (p ≫ j)).sheafFiber.map _)
  let e := localizationRestrictionStalk (R := R) j p
  have := localization_restriction_isIso j F
  have : IsIso ((res ⋙ (Scheme.pointSmallEtale p).sheafFiber).map ((adj).counit.app F)) :=
    inferInstanceAs (IsIso ((Scheme.pointSmallEtale p).sheafFiber.map ((res).map _)))
  exact (MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso e).app (Arrow.mk ((adj).counit.app F))) |>.mp this

/-- The canonical inclusion of the open part into a sheaf is a monomorphism. -/
theorem localization_counit_mono (F : Sheaf X.smallEtaleTopology Mod) :
    Mono ((adj).counit.app F) := by
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectMonomorphisms Mod).mono_iff _).mpr
  rintro ⟨_,⟨x⟩⟩
  let s := geometricPoint x
  change Mono ((Scheme.pointSmallEtale s).sheafFiber.map _)
  by_cases hs : s default ∈ Set.range j
  · have := localization_interior_isIso j F s hs
    infer_instance
  · exact (extensionByZero_geometricBoundary j ((res).obj F) s hs).mono _

/-- The canonical localization sequence, with boundary given by the sheaf cokernel. -/
def openLocalization (F : Sheaf X.smallEtaleTopology Mod) :=
  ShortComplex.mk ((adj).counit.app F) (cokernel.π _) (cokernel.condition _)

theorem openLocalization_shortExact (F : Sheaf X.smallEtaleTopology Mod) :
    (openLocalization j F).ShortExact :=
  { exact := ShortComplex.exact_cokernel _
    mono_f := localization_counit_mono j F
    epi_g := inferInstanceAs (Epi (cokernel.π _)) }

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)

/-- The boundary quotient has zero stalk on the entire open. -/
theorem openLocalization_zero_on_open (F : Sheaf X.smallEtaleTopology Mod)
    (hs : s default ∈ Set.range j) :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj (openLocalization j F).X₃) :=
  ((openLocalization_shortExact j F).map_of_exact (Scheme.pointSmallEtale s).sheafFiber).isIso_f_iff.mp
    (localization_interior_isIso j F s hs)

/-- At each complementary point the quotient map itself induces an isomorphism. -/
theorem openLocalization_boundary_isIso (F : Sheaf X.smallEtaleTopology Mod)
    (hs : s default ∉ Set.range j) :
    IsIso ((Scheme.pointSmallEtale s).sheafFiber.map (openLocalization j F).g) :=
  ((openLocalization_shortExact j F).map_of_exact (Scheme.pointSmallEtale s).sheafFiber).isIso_g_iff.mpr
    (extensionByZero_geometricBoundary j ((res).obj F) s hs)

variable (M : ModuleCat.{0} R)
local notation "Ab" => AddCommGrpCat.{0}
local notation "H" => sheafCompose X.smallEtaleTopology (forget₂ Mod Ab)

local notation "CX" => (constantSheaf X.smallEtaleTopology Mod).obj M
local notation "CU" => (constantSheaf U.smallEtaleTopology Mod).obj M
local notation "AX" => (constantSheaf X.smallEtaleTopology Ab).obj ((forget₂ Mod Ab).obj M)

def constantOpenRestriction :
    (CU) ≅ ((openSite j).sheafPushforwardContinuous Mod _ _).obj (CX) :=
  (arithmeticPullbackConstant Mod j _).symm ≪≫ (arithmeticPullbackOpenRestriction Mod j).app _

def constantUnderlyingAbelian : (H).obj (CX) ≅ (AX) := by
  letI : (forget₂ Mod Ab).IsLeftAdjoint := inferInstanceAs
    ((ModuleCat.restrictScalars.{0} (Int.castRingHom R) ⋙ forget₂ (ModuleCat.{0} ℤ) Ab).IsLeftAdjoint)
  exact (constantCommuteCompose X.smallEtaleTopology (forget₂ Mod Ab)).app M

/-- The inclusion of compact constant coefficients into the constant sheaf on the ambient scheme. -/
def compactConstantInclusion :
    compactAbelianSheaf j (CU) ⟶ (AX) :=
  (H).map ((extensionByZero j R).map (constantOpenRestriction j M).hom) ≫
    (H).map ((openLocalization j (CX)).f) ≫ (constantUnderlyingAbelian (X := X) M).hom

theorem compactConstantInclusion_mono : Mono (compactConstantInclusion j M) := by
  let f := (extensionByZeroAdjunction j).counit.app (CX)
  have hf : Mono f := localization_counit_mono j _
  have : Mono f.hom := (sheafToPresheaf X.smallEtaleTopology Mod).map_mono f
  have app (V) : Mono (((H).map f).hom.app V) :=
    inferInstanceAs (Mono ((forget₂ Mod Ab).map (f.hom.app V)))
  have : Mono ((H).map f) :=
    (sheafToPresheaf X.smallEtaleTopology Ab).mono_of_mono_map (NatTrans.mono_of_mono_app ((H).map f).hom)
  change Mono ((H).map _ ≫ (H).map ((extensionByZeroAdjunction j).counit.app _) ≫ _)
  exact mono_comp _ ((H).map f ≫ (constantUnderlyingAbelian (X := X) M).hom)

/-- The short exact localization sequence in the abelian sheaves used for compact cohomology. -/
def compactConstantLocalization :=
  ShortComplex.mk (compactConstantInclusion j M) (cokernel.π _) (cokernel.condition _)

theorem compactConstantLocalization_shortExact : (compactConstantLocalization j M).ShortExact :=
  { exact := ShortComplex.exact_cokernel _
    mono_f := compactConstantInclusion_mono j M
    epi_g := inferInstanceAs (Epi (cokernel.π _)) }

set_option maxHeartbeats 550000 in
theorem compactConstantLocalization_zero_on_open (hs : s default ∈ Set.range j) :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj (compactConstantLocalization j M).X₃) := by
  let Φ := Scheme.pointSmallEtale s
  apply ((compactConstantLocalization_shortExact j M).map_of_exact Φ.sheafFiber).isIso_f_iff.mp
  have := localization_interior_isIso j (CX) s hs
  let e := Φ.sheafFiberCompIso (forget₂ Mod Ab)
  have h : IsIso ((Φ.sheafFiber ⋙ forget₂ Mod Ab).map ((openLocalization j (CX)).f)) :=
    inferInstanceAs (IsIso ((forget₂ Mod Ab).map (Φ.sheafFiber.map ((extensionByZeroAdjunction j).counit.app _))))
  have key := ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso e).app (Arrow.mk (openLocalization j (CX)).f))).mpr h
  change IsIso (Φ.sheafFiber.map ((H).map _ ≫ (H).map ((openLocalization j (CX)).f) ≫ _))
  simp only [Functor.map_comp]
  have : IsIso (Φ.sheafFiber.map ((H).map ((openLocalization j (CX)).f))) := key
  infer_instance

/-- The mod-two map used with the Kummer sequence on the complete curve. -/
abbrev compactModTwoInclusion := compactConstantInclusion j (ModuleCat.of (ZMod 2) (ZMod 2))

end DimensionGrowth.EtaleCompactSections
