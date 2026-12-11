/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCurveAdicSecond
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePencilBoundaryLocalization
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleTwoPowerConstantVanishing

/-! In every degree at least two, the universal finite-level compact group
is the ordinary constant-coefficient group of the proper smooth curve
normalizing the full additive cover. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] finiteCoverNormalization_open
variable {K k A : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] [Field k] [Fintype k]
  [CommRing A] [IsDomain A] [Algebra k A] (r : A) [IsDomain (Cover k r)]
  (D : K[X]) (nz : D ≠ 0) (g : Spec (.of A) ⟶ parameterOpen D) [IsFinite g] [Etale g]
local notation "et" => (finiteEtale_fibre k A r).1
local notation "Z" => siteObject k r et
local notation "c" => parameterCompactification K D
local notation "j" => (g ≫ (c).j).toNormalization
local notation "J" => (((Z).hom ≫ g) ≫ (c).j).toNormalization
local notation "C" => (((Z).hom ≫ g) ≫ (c).j).normalization
local notation "f" => (((Z).hom ≫ g) ≫ (c).j).fromNormalization ≫ (c).p

local instance coverSiteFinite : IsFinite (Z).hom := by
  let : Module.Finite A (Cover k r) := Module.Finite.of_basis (finiteEtale_fibre k A r).2.some
  exact (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap A (Cover k r)))).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)

abbrev properCoverCohomology (n i : ℕ) := ordinaryTwoPowerCohomology C n i

omit [IsAlgClosed K] [NeZero (2:K)] [IsDomain (Cover k r)] [Etale g] in
theorem properCoverCohomology_of_modTwo (i : ℕ)
    (binary : Subsingleton (properCoverCohomology (k := k) r D g 1 i)) (n : ℕ) :
    Subsingleton (properCoverCohomology (k := k) r D g n i) :=
  ordinaryTwoPowerCohomology_of_modTwo C i binary n

include nz in
def topTwistCurve_universalHigher (n i : ℕ) :
    topTwistAdicLevel (k := k) r j n (i+2) ≃+ properCoverCohomology (k := k) r D g n (i+2) := by
  let R := ZMod (2^n)
  let h : (Z).left ⟶ parameterOpen D := (Z).hom ≫ g
  let b := (finiteEtale_fibre k A r).2.some
  let : Module.Finite A (Cover k r) := Module.Finite.of_basis b
  let : IsFinite (Z).hom := (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap A (Cover k r)))).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  let : Etale (Z).hom := (Z).prop
  let : IsIntegral (Z).left := inferInstanceAs (IsIntegral (Spec (.of (Cover k r))))
  let : IsFinite h := inferInstanceAs (IsFinite ((Z).hom ≫ g))
  let : Etale h := inferInstanceAs (Etale ((Z).hom ≫ g))
  let split := finiteEtaleBasisSheets et b
  let sur := split.choose_spec.choose_spec.choose
  let sheet := split.choose_spec.choose_spec.choose_spec.choose
  let enum := split.choose_spec.choose_spec.choose_spec.choose_spec
  let : Finite {x : C // x ∉ Set.range J} := integralParameterCurve_finiteBoundary D nz (Y := (Z).left) h
  have : IsFinite (h ≫ (c).j).fromNormalization := ParameterProjectiveLine.parameterCover_normalization_finite K D h
  obtain ⟨_, sm⟩ := integralParameterCover_smooth D (U := (Z).left) h
  let a := AddEquiv.ofBijective (Sheaf.H.map (compactConstantInclusion J (ModuleCat.of R R)) (i+2))
    (compactConstantCohomology_finiteBoundary J (f) (ModuleCat.of R R) i)
  exact (compactRestrictionCohomologyEquiv j (algebraMap R (Level k n)) (regularCharacterSheafIso r et R) (i+2)).trans
    ((integralParameterCurve_permutationShapiro D g Z sur sheet enum R (i+2)).trans a)

include nz in
theorem topTwistCurve_adicHigher_of_proper (i : ℕ)
    (van : ∀ n : ℕ, Subsingleton (properCoverCohomology (k := k) r D g n (i+2)))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit (topTwistAdicDiagram (k := k) r j (i+2)))) := by
  apply (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).map_isZero
  apply (limit.isLimit _).isZero_pt
  apply (topTwistAdicDiagram (k := k) r j (i+2)).isZero_iff.mpr
  intro a
  apply ModuleCat.isZero_iff_subsingleton.mpr
  let _ := van a.unop
  exact (topTwistCurve_universalHigher (k := k) r D nz g a.unop i).injective.subsingleton

end DimensionGrowth
