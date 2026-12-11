/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoverVanishingModels
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoverVanishingTransfer
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerFiniteCompactification
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityChosenCompactComparison
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonProperBaseChange

/-! Low compact ranks of the true quadratic twist follow from constant
binary compact cohomology on the composite of the quadratic and additive covers. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier EtaleCompactSections EtaleLinearHom
attribute [local instance] Sheaf.monoidalCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] {A : Type} [CommRing A] [Nontrivial A] [Algebra L A]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [NeZero (2:Ω)] [Algebra L Ω] [Algebra Ω A] [Algebra.FiniteType Ω A]
    (r u : A) (hu : IsUnit u) (et : Algebra.Etale A (KummerSign.Cover u))
local notation "quad" => KummerSign.Cover u
local notation "O" => ↥(characterOrder ι ψ)
local notation "φ" => algebraMap A (quad)
local notation "π" => Spec.algebraMap A (quad)
local notation "baseMap" => Spec.algebraMap Ω A
local notation "sign" => KummerSign.signSheaf u et (O)
local notation "twist" => orderTraceDiagram ι ψ L r ⋙ tensorCoefficientRight (sign)
local notation "coverPhase" => (φ) r
local notation "addCover" => ArtinSchreierTwist.Cover L (coverPhase)
local notation "coverMap" => Spec.algebraMap (quad) (addCover) ≫ Spec.algebraMap Ω (quad)

include hu in
/-- The true sign compact rank on any base model vanishes. The single
cohomological input is binary compact cohomology on the composite cover. -/
theorem signedOrderRank_of_binaryModels (C : TauCeti.Compactification (baseMap)) (odd : ringChar k ≠ 2)
    (q : ℕ) (binary : ∀ J : TauCeti.Compactification (coverMap), Subsingleton (fourierStacksConstantCompactExt J.j (ZMod 2) q)) :
    orderSystemRank ι ψ C.j q (twist) = 0 := by
  let two := (NeZero.ne (2:Ω)).isUnit
  have twoA : IsUnit (2:A) := by simpa only [map_ofNat] using two.map (algebraMap Ω A)
  let basis := (KummerSign.cover_finiteEtale u hu twoA).2.some
  let : Nontrivial (quad) := basis.repr.toEquiv.nontrivial
  have : Module.Finite A (quad) := Module.Finite.of_basis basis
  have : Algebra.FiniteType Ω (quad) := Algebra.FiniteType.trans (S:=A) inferInstance inferInstance
  have : IsNoetherianRing (quad) := Algebra.FiniteType.isNoetherianRing Ω (quad)
  let V := KummerSign.siteObject u et
  have : IsFinite V.hom := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  obtain ⟨T,_,sur,sheets,enum⟩ := finiteEtaleBasisSheets et basis
  obtain ⟨M,W,i,g,oi,fg,sq⟩ := KummerSign.finiteCompactification Ω u hu
  have baseEq : (π) ≫ (baseMap) = Spec.algebraMap Ω (quad) := by
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq Ω A (quad)).symm)
  have : QuasiCompact i := quasiCompact_of_noetherianSpace_source i
  let J : TauCeti.Compactification (Spec.algebraMap Ω (quad)) := TauCeti.Compactification.ofHom i (g ≫ M.p)
    (by rw [← Category.assoc,←sq.w,Category.assoc,M.obj.ι_π,baseEq])
  let pull := orderPhaseDiagram_pullback ι ψ L (IsScalarTower.toAlgHom L A (quad)) r (coverPhase) rfl odd
  let triv := tensorDiagram_pullback (π) _ _ pull (sign) _ (KummerSign.signSheaf_onCover Ω two u et (O) hu) ≪≫
    tensorDiagram_unit (orderTraceDiagram ι ψ L (coverPhase))
  have cmp := (EndpointOrthogonality.compactModels_of_baseChange C M (twist) (fun a ↦
    ⟨2^a.unop,pow_pos (by decide) _,coefficientAnnihilator_map (tensorCoefficientRight (sign))
      (orderTraceDiagram_exponent ι ψ L r a.unop)⟩) (fun h _ ↦ Marmon.proper_torsionBaseChange h)
    (fun h _ ↦ Marmon.proper_torsionBaseChange h) q).some
  apply orderSystemRank_zero_of_compactAnnihilator ι ψ C.j (twist) q 2 (by decide)
  intro a
  have z := orderTraceLevel_of_binaryModels ι ψ L Ω (coverPhase) J q ((Algebra.ringChar_eq k L) ▸ odd) binary a
  let H := fourierCompactModuleFunctor i (O) q
  have vanished := z.of_iso (H.mapIso (triv.app a))
  have vanish : Subsingleton (compactCohomology i
      ((arithmeticPullback V.hom (ModuleCat (O))).obj ((twist).obj a)) q) := ModuleCat.subsingleton_of_isZero vanished
  have kill := coverDegree_annihilatesCompact V M.j i g sq ((twist).obj a) sheets sur enum q vanish
  rw [Fintype.card_fin] at kill
  have killM : (2:ℕ) • 𝟙 (((twist) ⋙ fourierCompactModuleFunctor M.j (O) q).obj a) = 0 := kill
  let e := cmp.app a
  apply (cancel_mono e.hom).mp
  rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp, ←Category.comp_id e.hom,
    ←Preadditive.comp_nsmul, show 2 • 𝟙 _=0 from killM, comp_zero]

end DimensionGrowth.BettiPhaseGraph
