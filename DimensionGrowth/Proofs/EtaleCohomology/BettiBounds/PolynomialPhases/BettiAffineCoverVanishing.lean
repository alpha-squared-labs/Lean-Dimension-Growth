/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCompactCharacterRetract
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtBinarySpecialization
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionTowerLevels
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderRepresentationLevels
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionCompactAmplitude
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonOpenBinaryPairing
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveRestriction
import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactConstantCoefficients
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonProperBaseChange
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityChosenCompactComparison

/-! A vanishing mod-two compact group on the finite étale additive cover
kills the actual character sheaf at each positive precision of its order. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier EtaleCompactSections ArtinSchreierTwist EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Oₙ" n:arg => characterOrderLevel ι ψ n

/-- Finite free dyadic coordinates identify the constant order-level compact
group with copies of cyclic compact cohomology, including when 2 ramifies. -/
theorem orderLevelConstantCompact_of_binary {V W : Scheme.{0}} (i : V ⟶ W) [IsOpenImmersion i]
    (q n : ℕ) (van : Subsingleton (fourierStacksConstantCompactExt i (ZMod 2) q)) :
    Subsingleton ((constantCompacts i (Oₙ (n+1)) q).obj (ModuleCat.of _ (Oₙ (n+1)))) := by
  let t := Fin (Module.finrank ℚ_[2] ↥(characterCoefficientField ι ψ))
  let R := Oₙ (n+1)
  let Z := ZMod (2^(n+1))
  let coord := orderResidueCoordinates ι ψ n
  let F := constantCompacts i ℤ q
  let : (extensionByZero i ℤ).IsLeftAdjoint := (extensionByZeroAdjunction i).isLeftAdjoint
  let : PreservesBinaryBiproducts (extensionByZero i ℤ) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  let : (extensionByZero i ℤ).Additive := Functor.additive_of_preservesBinaryBiproducts _
  let : F.Additive := inferInstanceAs (constantCompacts i ℤ q).Additive
  let v (_ : t) := (ModuleCat.restrictScalars (Int.castRingHom Z)).obj (ModuleCat.of Z Z)
  let c := (coord.toIntLinearEquiv (modM := ((ModuleCat.restrictScalars (Int.castRingHom R)).obj (ModuleCat.of R R)).isModule)
    (modM₂ := Pi.module t (fun i ↦ ↥(v i)) ℤ)).toModuleIso
  let eqv := constantCompactRestriction i (Int.castRingHom R) (ModuleCat.of R R) q ≪≫
    F.mapIso c ≪≫ cohomologyProduct F v
  have binary := (Marmon.complementCompactBinaryExt i q).surjective.subsingleton
  have : Subsingleton (fourierStacksConstantCompactExt i Z q) :=
    @Function.Injective.subsingleton _ _ _ (Marmon.complementCompactCyclicExt i (2^(n+1)) q).injective
      (Marmon.complementCompactVanishing_of_binary i q binary n)
  have : Subsingleton ((constantCompacts i Z q).obj (ModuleCat.of Z Z)) :=
    ((fourierStacksConstantCompactEquiv i Z q).trans (fourierStacksConstantCompactExtEquiv i Z q)).injective.subsingleton
  have hv (a : t) : Subsingleton (F.obj (v a)) :=
    (constantCompactRestriction i (Int.castRingHom Z) (ModuleCat.of Z Z) q).addCommGroupIsoToAddEquiv.surjective.subsingleton
  exact @Function.Injective.subsingleton _ _ _ eqv.addCommGroupIsoToAddEquiv.injective
    (show Subsingleton (∀ a : t, F.obj (v a)) from ⟨fun x y ↦ funext fun a ↦ (hv a).allEq _ _⟩)

variable (L : Type) [Field L] [Fintype L] [Algebra k L] {A : Type} [CommRing A] [Algebra L A] [Nontrivial A]
    (r : A) {X W : Scheme.{0}} (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (i : Spec (.of (Cover L r)) ⟶ W) [IsOpenImmersion i] (g : W ⟶ X) [IsFinite g]
    (sq : IsPullback (Spec.algebraMap A (Cover L r)) i j g)

include sq in
/-- Compact Shapiro on the actual finite model, followed by the odd-degree
idempotent defining the Artin–Schreier character. The degree q is arbitrary. -/
theorem orderTraceCompact_of_coverBinary (odd : ringChar L ≠ 2) (q n : ℕ)
    (van : Subsingleton (fourierStacksConstantCompactExt i (ZMod 2) q)) :
    Subsingleton (compactCohomology j ((orderTraceDiagram ι ψ L r).obj (op (n+1))) q) := by
  let R := Oₙ (n+1)
  let et := (finiteEtale_fibre L A r).1
  let V := siteObject L r et
  let χ := orderTraceCharacterLevel ι ψ L (n+1)
  let π := Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^(n+1))
  let S := fourierCoverUnit L r R
  let basis := (finiteEtale_fibre L A r).2.some
  have : Module.Finite A (Cover L r) := Module.Finite.of_basis basis
  have : IsFinite V.hom := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  obtain ⟨T,inst,sur,sheets,enum⟩ := finiteEtaleBasisSheets et basis
  let cmp := (extensionByZero j R).mapIso (permutationSchemeDirectImageIso V R sur sheets enum) ≪≫
    properDirectImageExtensionByZeroIso sq S
  let H := sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} _ q
  let sh := ((H.mapIso cmp).addCommGroupIsoToAddEquiv).trans
    (finiteDirectImageCohomology g (EtaleBaseChange.finite_coverLiftNeighborhoods g) (compactAbelianSheaf i S) q)
  have : Subsingleton (compactCohomology i S q) := orderLevelConstantCompact_of_binary ι ψ i q n van
  have : Subsingleton (compactCohomology j (ArtinSchreierTwist.permutationSheaf r et R) q) := sh.injective.subsingleton
  have card : IsUnit (Fintype.card L : ℤ_[2]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr (Nat.coprime_two_right.mpr
      (Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two odd))).symm)
  have unit : IsUnit (Fintype.card L : R) := by
    simpa only [map_natCast] using (card.map (algebraMap ℤ_[2] (O))).map π
  let a := compactCharacterRetract r et χ j unit q
  have hc : Subsingleton (compactCohomology j (characterSheaf r et χ) q) :=
    ((AddCommGrpCat.mono_iff_injective a.i).mp inferInstance).subsingleton
  let e := (compactRestrictionNatIso π j q).app (characterSheaf r et χ)
  exact @Function.Surjective.subsingleton _ _ _ hc e.toLinearEquiv.surjective

open Stacks.EtaleCohomology
attribute [local instance] HasDerivedCategory.standard
local notation "base" => Spec (CommRingCat.of A)
local notation "T" => orderTraceDiagram ι ψ L r
local notation "up" => sheafCompose (base).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))

/-- The rank of the inverse limit vanishes on any supplied compactification
when the compatible model of the finite cover has zero binary compact group. -/
theorem orderTraceRank_of_coverBinary {Ω : Type} [Field Ω] (f : (base) ⟶ Spec (.of Ω))
    (C : TauCeti.Compactification f) (D : CompactificationOf (Over.mk f))
    (g : W ⟶ C.Xbar) [IsFinite g] (sq : IsPullback (Spec.algebraMap A (Cover L r)) i C.j g)
    (odd : ringChar L ≠ 2) (q : ℕ) (van : Subsingleton (fourierStacksConstantCompactExt i (ZMod 2) q)) :
    multiplierCompactOrderRank ι ψ f D q ((T) ⋙ (up)) = 0 := by
  let J := TauCeti.Compactification.ofHom D.immersion D.toBase (f:=f) (Over.w D.obj.hom)
  let eq := (EndpointOrthogonality.compactModels_of_baseChange J C (T) (fun a ↦
    ⟨2^a.unop,pow_pos (by decide) _,orderTraceDiagram_exponent ι ψ L r a.unop⟩)
    (fun h _ ↦ Marmon.proper_torsionBaseChange h) (fun h _ ↦ Marmon.proper_torsionBaseChange h) q).some
  apply multiplierCompactOrderRank_zero_of_levels
  intro a
  have zC : IsZero ((fourierCompactModuleFunctor C.j (O) q).obj ((T).obj a)) := by
    obtain ⟨n,rfl⟩ := Opposite.op_surjective a
    cases n with
    | zero =>
      have h := orderTraceDiagram_exponent ι ψ L r 0
      have z : IsZero ((T).obj (op 0)) := (IsZero.iff_id_eq_zero _).mpr (by simpa using h)
      exact (fourierCompactModuleFunctor C.j (O) q).map_isZero z
    | succ n =>
      exact @ModuleCat.isZero_of_subsingleton _ _ _ (orderTraceCompact_of_coverBinary ι ψ L r C.j i g sq odd q n van)
  have zj := zC.of_iso (eq.app a)
  let cmp := (EndpointOrthogonality.compactModuleComparison (O) Ω f D q).app ((T).obj a)
  exact (((ModuleCat.uliftFunctor.{1,0} (O)).map_isZero zj).of_iso cmp.symm)

end DimensionGrowth.BettiPhaseGraph
