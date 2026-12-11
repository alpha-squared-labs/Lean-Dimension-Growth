/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilConstantFieldAction
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionLinearBaseExtension

/-! Base change of extension by zero across the cartesian square of an
open immersion. The comparison is natural on the entire small étale
site, with coefficients in a fixed module category. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EtaleCompactSections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U X V Y : Scheme.{0}} {j : U ⟶ X} {i : V ⟶ Y}
  [IsOpenImmersion j] [IsOpenImmersion i] {v : V ⟶ U} {f : Y ⟶ X}
  (square : IsPullback v i j f)

def openCartesianObject (W : U.Etale) :
    (etaleBaseChange v ⋙ openSite i).obj W ≅ (openSite j ⋙ etaleBaseChange f).obj W := by
  let pb := (IsPullback.of_hasPullback W.hom v).paste_vert square
  exact MorphismProperty.Over.isoMk pb.isoPullback pb.isoPullback_hom_snd

/-- Base changing an étale neighbourhood of the open either before or
after postcomposing with its inclusion gives the same neighbourhood. -/
def openCartesianSiteIso :
    etaleBaseChange v ⋙ openSite i ≅ openSite j ⋙ etaleBaseChange f := by
  refine NatIso.ofComponents (openCartesianObject square) ?_
  intro W W' h
  apply (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective
  change ((etaleBaseChange v).map h).left ≫ (openCartesianObject square W').hom.left =
    (openCartesianObject square W).hom.left ≫ ((etaleBaseChange f).map ((openSite j).map h)).left
  let p := (IsPullback.of_hasPullback W.hom v).paste_vert square
  let q := (IsPullback.of_hasPullback W'.hom v).paste_vert square
  change _ ≫ q.isoPullback.hom = p.isoPullback.hom ≫ _
  let a := ((etaleBaseChange v).map h).left
  let b := ((etaleBaseChange f).map ((openSite j).map h)).left
  have af : a ≫ pullback.fst W'.hom v = pullback.fst W.hom v ≫ h.left :=
    pullback.lift_fst ..
  have bf : b ≫ pullback.fst (W'.hom ≫ j) f = pullback.fst (W.hom ≫ j) f ≫ h.left :=
    pullback.lift_fst ..
  have asnd : a ≫ pullback.snd W'.hom v = pullback.snd W.hom v := pullback.lift_snd ..
  have bsnd : b ≫ pullback.snd (W'.hom ≫ j) f = pullback.snd (W.hom ≫ j) f := pullback.lift_snd ..
  change a ≫ q.isoPullback.hom = p.isoPullback.hom ≫ b
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, q.isoPullback_hom_fst, af, bf, p.isoPullback_hom_fst_assoc]
  · rw [Category.assoc, Category.assoc, q.isoPullback_hom_snd, bsnd, p.isoPullback_hom_snd,
        ← Category.assoc, asnd]

/-- Pullback of the compactified coefficient sheaf is the extension
by zero of its actual inverse image on the open. -/
def extensionByZeroArithmeticIso (R : Type) [CommRing R] :
    extensionByZero j R ⋙ arithmeticPullback f (ModuleCat.{0} R) ≅
      arithmeticPullback v (ModuleCat.{0} R) ⋙ extensionByZero i R := by
  let A := ModuleCat.{0} R
  let a := (extensionByZeroAdjunction (R := R) j).comp
    ((etaleBaseChange f).sheafAdjunctionContinuous A X.smallEtaleTopology Y.smallEtaleTopology)
  let b := ((etaleBaseChange v).sheafAdjunctionContinuous A U.smallEtaleTopology V.smallEtaleTopology).comp
    (extensionByZeroAdjunction (R := R) i)
  letI := Functor.isContinuous_comp (openSite j) (etaleBaseChange f)
    U.smallEtaleTopology X.smallEtaleTopology Y.smallEtaleTopology
  let ri := Functor.sheafPushforwardContinuousComp' (openCartesianSiteIso square) A
    U.smallEtaleTopology V.smallEtaleTopology Y.smallEtaleTopology
  let rj := Functor.sheafPushforwardContinuousComp (openSite j) (etaleBaseChange f) A
    U.smallEtaleTopology X.smallEtaleTopology Y.smallEtaleTopology
  exact (conjugateIsoEquiv b a).symm (ri ≪≫ rj.symm)

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients

variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local notation "C" => parameterCompactification k (fixedSquareDiscriminant m d e)
local notation "Cg" => parameterCompactification κ (fixedSquareDiscriminant (inc m) (inc d) (inc e))
local notation "π" => pencilLineProjection k
local notation "πU" => pencilOpenProjection m d e
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩

/-- The compactified geometric finite torsion module is the actual
inverse image of its arithmetic counterpart, for every precision. -/
def geometricCompactTorsionIso (n : ℕ) :
    (arithmeticPullback π (ModuleCat.{0} (ZMod (2^n)))).obj
      ((extensionByZero (C).j (ZMod (2^n))).obj (torsionModuleSheaf m d e n)) ≅
    (extensionByZero (Cg).j (ZMod (2^n))).obj (torsionModuleSheaf (inc m) (inc d) (inc e) n) :=
  (extensionByZeroArithmeticIso (pencilProjection_isPullback m d e) (ZMod (2^n))).app _ ≪≫
    (extensionByZero (Cg).j _).mapIso (geometricTorsionModuleSheafIso m d e n)

/-- The source of the twisted finite dual also descends after scalar
extension to the original field's finite group ring. -/
def geometricExtendedTorsionIso [Fintype k] (n : ℕ) :
    let F := ModuleCat.extendScalars.{0,0,0} (algebraMap (ZMod (2^n)) (Level k n))
    (arithmeticPullback πU (ModuleCat.{0} (Level k n))).obj
        ((Sheaf.composeAndSheafify _ F).obj (torsionModuleSheaf m d e n)) ≅
      (Sheaf.composeAndSheafify _ F).obj (torsionModuleSheaf (inc m) (inc d) (inc e) n) :=
  let φ := algebraMap (ZMod (2^n)) (Level k n)
  ((etaleBaseChange πU).composeAndSheafifyCompSheafPullbackIso
    (ModuleCat.extendRestrictScalarsAdj.{0,0,0} φ)).app _ ≪≫
    (Sheaf.composeAndSheafify _ (ModuleCat.extendScalars.{0,0,0} φ)).mapIso
      (geometricTorsionModuleSheafIso m d e n)

end DimensionGrowth.FixedSquareEllipticOpen
