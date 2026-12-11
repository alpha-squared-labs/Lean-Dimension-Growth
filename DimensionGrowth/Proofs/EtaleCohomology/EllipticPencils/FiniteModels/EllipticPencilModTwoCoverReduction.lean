/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactCoverTopTrace
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierOddDegreeRetract
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.ModTwoTorsionPermutation

/-! Reduction of the first nonzero precision in the geometric pencil to
the permutation coefficients of the finite étale covers. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
namespace DimensionGrowth.EtaleLinearHom
set_option quotPrecheck false

variable {S : Scheme.{0}} {R : Type} [CommRing R] {F F' G G' : ModSheaf S R}
  (i : F' ⟶ F) (r : G ⟶ G')
local notation "overAt" U:arg => S.smallEtaleTopology.overPullback (ModuleCat.{0} R) U

def homOnSlice (U : S.Etale) : localMaps F G U →ₗ[R] localMaps F' G' U where
  toFun u := (overAt U).map i ≫ u ≫ (overAt U).map r
  map_add' a b := by simp only [Preadditive.add_comp,Preadditive.comp_add]
  map_smul' a b := by simp only [Linear.smul_comp,Linear.comp_smul]; rfl

include i r in
/-- Internally precompose and postcompose the actual morphisms of
module sheaves on each étale slice. -/
def linearHomArrow : linearHomSheaf F G ⟶ linearHomSheaf F' G' where
  hom := {
    app U := ModuleCat.ofHom ((sectionsEquiv F' G' U.unop).symm.toLinearMap.comp
      ((homOnSlice i r U.unop).comp (sectionsEquiv F G U.unop).toLinearMap))
    naturality := by
      intro U V a
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply (sectionsEquiv F' G' V.unop).injective
      let z := sectionsEquiv F G U.unop x
      change (sectionsEquiv F' G' V.unop) ((sectionsEquiv F' G' V.unop).symm
        (homOnSlice i r V.unop ((sectionsEquiv F G V.unop) ((sectionsEquiv F G V.unop).symm (restrictLinear F G a.unop z))))) =
        (sectionsEquiv F' G' V.unop) ((sectionsEquiv F' G' V.unop).symm
          (restrictLinear F' G' a.unop ((sectionsEquiv F' G' U.unop) ((sectionsEquiv F' G' U.unop).symm (homOnSlice i r U.unop z)))))
      simp only [LinearEquiv.apply_symm_apply]
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext W
      rfl }

private theorem linearHomArrow_apply (U : S.Etale) (x : smallSection F G U) :
    (sectionsEquiv F' G' U) ((linearHomArrow i r).hom.app (op U) x) =
      (overAt U).map i ≫ (sectionsEquiv F G U x) ≫ (overAt U).map r :=
  (sectionsEquiv F' G' U).apply_symm_apply _

/-- A retract in each coefficient variable gives a retract of the
internal Hom sheaves, contravariantly in the torsion variable. -/
def linearHomRetract (source : Retract F F') (target : Retract G G') :
    Retract (linearHomSheaf F G) (linearHomSheaf F' G') where
  i := linearHomArrow source.r target.i
  r := linearHomArrow source.i target.r
  retract := by
    apply Sheaf.hom_ext
    ext U x
    apply (sectionsEquiv F G U.unop).injective
    change (sectionsEquiv F G U.unop) ((linearHomArrow source.i target.r).hom.app U
      ((linearHomArrow source.r target.i).hom.app U x)) = (sectionsEquiv F G U.unop) x
    erw [linearHomArrow_apply source.i target.r U.unop,linearHomArrow_apply source.r target.i U.unop]
    simp only [Category.assoc, ← Functor.map_comp, Retract.retract]
    rw [← Category.assoc,← Functor.map_comp,source.retract,(overAt U.unop).map_id,(overAt U.unop).map_id]
    exact (Category.id_comp _).trans (Category.comp_id _)

end DimensionGrowth.EtaleLinearHom

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleLinearHom EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
  [NeZero (2:K)] [NeZero (3:K)] (m d e : K)
local notation "A" => FixedSquareEllipticOpen.Ring m d e
local notation "S" => Spec (CommRingCat.of A)
local notation "J" => (S).smallEtaleTopology
local notation "Λ" => Level k 1
local notation "Z" => ArtinSchreierTwist.siteObject k (parameter m d e) (parameterCover_etale_over k m d e)
local notation "P" => coverPermutationSheaf Λ (Z)
local notation "E" => Sheaf.composeAndSheafify (J) (ModuleCat.extendScalars.{0,0,0} (algebraMap (ZMod (2^1)) Λ))
local notation "T" => torsionModuleSheaf m d e 1
local notation "D" => torsionTwistedDual m d e 1 k

/-- Actual global splitting in the additive-character variable at
modulo two, before any operation on cohomology. -/
def modTwoTwistCoverRetract (odd : ringChar k ≠ 2) :
    Retract D (linearHomSheaf ((E).obj T) P) :=
  linearHomRetract (.refl _) (modTwoCharacterRetract (parameter m d e)
    (parameterCover_etale_over k m d e) (universal k (ZMod (2^1))) odd)

/-- The first finite detection problem reduces to compact detection on
the internal Hom of the two cover modules as soon as the three-sheet
torsion summand is supplied on the small étale site. -/
theorem modTwoDetection_of_coverHom (C : TauCeti.Compactification (parameterStructure (fixedSquareDiscriminant m d e)))
    (odd : ringChar k ≠ 2) (V : (S).Etale)
    (torsion : Retract T (coverPermutationSheaf (ZMod (2^1)) V))
    (trace : compactTopDetected C.j (linearHomSheaf ((E).obj (coverPermutationSheaf (ZMod (2^1)) V)) P)) :
    TopDualDetectionAt (k := k) m d e C 1 :=
  compactTopDetected_retract C.j
    (linearHomRetract (torsion.map (E)) (modTwoCharacterRetract (parameter m d e)
      (parameterCover_etale_over k m d e) (universal k (ZMod (2^1))) odd)) trace

end DimensionGrowth.FixedSquareEllipticOpen
