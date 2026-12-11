/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerSquare
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphWeightedTower

/-! The integral sign sheaf becomes the tensor unit on the actual finite
étale square-root cover. This identifies all levels of the signed phase
there with the ordinary additive coefficient diagram. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace DimensionGrowth.KummerSign
open EtaleCompactSections EtaleLinearHom EndpointOrthogonality BettiPhaseGraph ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] Sheaf.monoidalCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K] (two : IsUnit (2 : K))
    {A : Type} [CommRing A] [Nontrivial A] [Algebra K A] (u : A) (et : Algebra.Etale A (Cover u))
    (R : Type) [CommRing R]

/-- A specified square root identifies the unscaled integral sign
line with the constant unit module over the entire scheme. -/
@[no_expose] def signSheaf_squareUnit (c : Aˣ) (square : (c : A)^2 = u) :
    signSheaf u et R ≅ 𝟙_ (ModSheaf (Spec (.of A)) R) := by
  let C := Spec (.of K)
  let B := Spec (.of A)
  let M := ModuleCat.{0} R
  let etK := (cover_finiteEtale (1 : K) isUnit_one two).1
  have twoA : IsUnit (2 : A) := by simpa only [map_ofNat] using two.map (algebraMap K A)
  let etA := (cover_finiteEtale (1 : A) isUnit_one twoA).1
  let F := signSheaf (1 : K) etK R
  let p := Spec.algebraMap K A
  let line := (stalkLine (1 : K) etK (RingHom.id K) R isUnit_one two).toModuleIso
  have id : Spec.map (CommRingCat.ofHom (RingHom.id K)) = 𝟙 C := Spec.map_id _
  let cst := (geometricPointConstantModule K R).app F
  let point := (pointStalkOfEq id F).symm ≪≫ line
  let constant := cst.symm ≪≫ (constantSheaf C.smallEtaleTopology M).mapIso point
  exact signSheaf_scale u 1 c (by simpa using square) et etA R ≪≫
    (signSheaf_baseChange (1 : K) (1 : A) (map_one _) etK etA R).symm ≪≫
    (arithmeticPullback p M).mapIso constant ≪≫ arithmeticPullbackConstant M p _ ≪≫
    (Sheaf.tensorUnitIsoConstantSheaf B.smallEtaleTopology M).symm

variable (hu : IsUnit u)
local notation "π" => Spec.algebraMap A (Cover u)

/-- The tautological root is a generator before inverting two in the
coefficient ring. -/
@[no_expose] def signSheaf_onCover :
    (arithmeticPullback (π) (ModuleCat.{0} R)).obj (signSheaf u et R) ≅
      𝟙_ (ModSheaf (Spec (.of (Cover u))) R) := by
  let g := algebraMap A (Cover u)
  have twoA : IsUnit (2 : A) := by simpa only [map_ofNat] using two.map (algebraMap K A)
  let b := (cover_finiteEtale u hu twoA).2.some
  letI : Nontrivial (Cover u) := b.repr.toEquiv.nontrivial
  letI : Algebra K (Cover u) := (g.comp (algebraMap K A)).toAlgebra
  have twoB : IsUnit (2 : Cover u) := by simpa only [map_ofNat] using twoA.map g
  let e := (cover_finiteEtale (g u) (hu.map g) twoB).1
  have unit : IsUnit (AdjoinRoot.root (equation u)) := by
    apply isUnit_of_dvd_unit (dvd_pow_self _ (by decide : 2 ≠ 0))
    rw [root_square]
    exact hu.map g
  exact signSheaf_baseChange u (g u) rfl et e R ≪≫
    signSheaf_squareUnit K two (g u) e R unit.unit (by rw [IsUnit.unit_spec, root_square])

variable {k : Type} [Field k] [Fintype k] [Algebra k A] (r : A)

/-- Pulling the entire signed diagram onto the quadratic cover removes
the sign factor while preserving every original additive transition. -/
@[no_expose] def signedTower_onCover :
    signedTower (k := k) r u et ⋙ arithmeticPullback (π) (ModuleCat.{0} (Integral k)) ≅
      fourierIntegralLevelDiagram (k := k) r ⋙ arithmeticPullback (π) (ModuleCat.{0} (Integral k)) := by
  let L := Integral k
  let D := fourierIntegralLevelDiagram (k := k) r
  let pb := arithmeticPullback (π) (ModuleCat.{0} L)
  exact tensorDiagram_pullback (π) D (D ⋙ pb) (Iso.refl _) _ _
    (signSheaf_onCover K two u et L hu) ≪≫ tensorDiagram_unit (D ⋙ pb)

end DimensionGrowth.KummerSign
