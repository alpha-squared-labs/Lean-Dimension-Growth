/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactImageComposition
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedGeometricFiniteRing
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFiniteCharacterVanishing
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineCurveCharacter

/-! The universal character on the normalized unit line at every binary
precision. Its only geometric group is cyclic, hence all odd-order deck
scalars fix it before the character is specialized. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine ArtinSchreierTwist
open ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def constantExtensionSameRange {U V X : Scheme.{0}} (i : U ⟶ X) (j : V ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion j] (eq : Set.range i = Set.range j)
    (R : Type) [CommRing R] (N : ModuleCat.{0} R) :
    (extensionByZero i R).obj ((constantSheaf U.smallEtaleTopology _).obj N) ≅
      (extensionByZero j R).obj ((constantSheaf V.smallEtaleTopology _).obj N) := by
  let e := IsOpenImmersion.isoOfRangeEq i j eq
  let M := ModuleCat.{0} R
  let G := (constantSheaf V.smallEtaleTopology M).obj N
  let ext := extensionByZero e.hom R
  have := extensionByZeroCounit_isIso_of_boundary e.hom G (fun x hx ↦ (hx (e.hom.surjective x)).elim)
  let h := ext.mapIso ((arithmeticPullbackConstant M e.hom N).symm ≪≫
    (arithmeticPullbackOpenRestriction M e.hom).app G) ≪≫ asIso ((extensionByZeroAdjunction e.hom).counit.app G)
  let w := IsOpenImmersion.isoOfRangeEq_hom_fac i j eq
  let changeOpen (a b : U ⟶ X) [IsOpenImmersion a] [IsOpenImmersion b] (hab : a = b) :
      extensionByZero a R ≅ extensionByZero b R := by subst b; exact Iso.refl _
  exact (changeOpen i (e.hom ≫ j) w.symm).app _ ≪≫
    (compactOpenExtensionComp e.hom j R).symm.app _ ≪≫ (extensionByZero j R).mapIso h

variable (K k : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] [Field k] [Fintype k] [Algebra k K]
local notation "D" => (1 : K[X])
local notation "A" => Localization.Away (D)
local notation "t" => algebraMap K[X] (A) X
local notation "et" => (finiteEtale_fibre k (A) (t)).1
local notation "Z" => siteObject k (t) (et)
local notation "c" => parameterCompactification K (D)
local notation "T" => standardLineProjectiveCompactification K
local notation "jz" => generatorCompactOpen K k (D)
local notation "R" n:arg => ZMod (2^n)
local notation "L" n:arg => Level k n
local notation "U" n:arg => universal k (R n)
local notation "χ" n:arg => characterSheaf (t) (et) (U n)
local instance : IsDomain (A) := Localization.Away.isDomain one_ne_zero

/-- Shapiro identifies the original universal unit-phase group with the
constant compact group of a single affine line in the generator coordinate. -/
@[no_expose] def regularUnit_generator (n d : ℕ) :
    compactCohomology (c).j (χ n) d ≃+ (constantCompacts (T).j (R n) d).obj (ModuleCat.of (R n) (R n)) := by
  let N := ModuleCat.of (R n) (R n)
  let G := (constantSheaf (Z).left.smallEtaleTopology (ModuleCat.{0} (R n))).obj N
  let F := coverPermutationSheaf (R n) (Z)
  let H := sheafCompose (c).Xbar.smallEtaleTopology (forget₂ (ModuleCat.{0} (R n)) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} _ d
  have : IsFinite (Z).hom := (generatorCover_properties K k (D) one_ne_zero).2.1
  let split := finiteEtaleBasisSheets (et) (finiteEtale_fibre k (A) (t)).2.some
  let m : F ≅ (etaleModuleDirectImage (Z).hom (R n)).obj G := permutationGeometricDirectImageIso (Z) (R n)
    split.choose_spec.choose_spec.choose split.choose_spec.choose_spec.choose_spec.choose split.choose_spec.choose_spec.choose_spec.choose_spec
  have eq : Set.range (jz) = Set.range (T).j := by
    rw [generatorCompactOpen_range, Polynomial.one_comp]
    let s := Spec.map (CommRingCat.ofHom (IsLocalization.atOne K[X] (A)).symm.toRingHom)
    have : IsIso s := standardLine_one_coordinates_isIso K
    change Set.range (c).j = Set.range (s ≫ (c).j)
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨x,rfl⟩ := s.surjective z
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨s x,rfl⟩
  let b := constantExtensionSameRange (jz) (T).j eq (R n) N
  exact (compactRestrictionCohomologyEquiv (c).j (algebraMap (R n) (L n)) (regularCharacterSheafIso (t) (et) (R n)) d).trans
    (((H.mapIso ((extensionByZero (c).j (R n)).mapIso m)).addCommGroupIsoToAddEquiv).trans
      ((generatorCompactShapiro K k (D) one_ne_zero G d).trans (H.mapIso b).addCommGroupIsoToAddEquiv))

@[no_expose] def regularUnit_top (n : ℕ) : compactCohomology (c).j (χ n) 2 ≃+ R n :=
  (regularUnit_generator K k n 2).trans (closedLineFiniteModule_compact_top K (2^n)
    (by simp [NeZero.ne (2 : K)]) (ModuleCat.of (R n) (R n)))

theorem regularUnit_off (n d : ℕ) (off : d ≠ 2) : Subsingleton (compactCohomology (c).j (χ n) d) := by
  have := closedLineFiniteModule_compact_off K (2^n) (by simp [NeZero.ne (2 : K)])
    (ModuleCat.of (R n) (R n)) d off
  exact (regularUnit_generator K k n d).injective.subsingleton

/-- Odd-order scalars fix the entire top group in each precision. -/
theorem regularUnit_top_fixed (odd : ringChar k ≠ 2) (n : ℕ) (a : k)
    (x : moduleCohomology ((extensionByZero (c).j (L n)).obj (χ n)) 2) : (U n) a • x = x :=
  twoPowerCyclic_character_fixed (M := ↑(moduleCohomology ((extensionByZero (c).j (L n)).obj (χ n)) 2)) (regularUnit_top K k n) (U n) odd a x

open EllipticArtinSchreier in
/-- On the geometric normalized polynomial line the actual inverse system
of compact groups specializes to zero at each nontrivial complex character
in every degree, using its given transition maps. -/
theorem regularUnit_specialization (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (d : ℕ) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (topTwistAdicDiagram (k := k) (X : K[X]) (T).j d))) := by
  by_cases eq : d = 2
  · subst d
    apply fourierAdic_specialize_of_cyclic _ _ 2 _ odd ι ψ nt
    intro n
    exact ⟨(standardLine_one_compactCohomology K (U n) 2).symm.trans (regularUnit_top K k n)⟩
  · apply (ModuleCat.extendScalars _).map_isZero
    apply (limit.isLimit _).isZero_pt
    apply (topTwistAdicDiagram (k := k) (X : K[X]) (T).j d).isZero_iff.mpr
    intro b
    have := regularUnit_off K k b.unop d eq
    exact ModuleCat.isZero_iff_subsingleton.mpr
      (standardLine_one_compactCohomology K (U b.unop) d).symm.injective.subsingleton

end DimensionGrowth.EndpointOrthogonality
