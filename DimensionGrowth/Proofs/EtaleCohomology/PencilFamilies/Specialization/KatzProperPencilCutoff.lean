/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperPencilRows
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzPencilCompactLeray
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierPhasePullback
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderCoordinateRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarFrequencyStrata
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactModuleDiagram
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SeparablyClosedFieldCohomology

/-! Transfer the finite-precision compact calculation on the proper pencil
to the rational group used in the Katz cutoff. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleLinearHom BettiPhaseGraph EllipticArtinSchreier
open ArtinSchreierTwist.FiniteCoefficients Stacks.ArtinSchreier MvPolynomial
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Coefficients
variable {k Ω A : Type} [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω] [CommRing A] [Nontrivial A]
    [Algebra k A] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r : A)
    (h : Spec (.of A) ⟶ Spec (.of Ω)) (J : CompactificationOf (Over.mk h))
    (B : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "O" => ↥(characterOrder ι ψ)
local notation "Rₘ" n:arg => characterOrderLevel ι ψ n
local notation "AS" n:arg => affineLineArtinSchreierSheaf k (Rₘ n) (orderTraceCharacterLevel ι ψ k n) B o
local notation "T" => fourierIntegralLevelDiagram (k := k) r
local notation "Y" => Spec (.of A)
local notation "extendO" => extendCoeff (Y) (characterOrderMap ι ψ).toRingHom
local notation "phase" => multiplierConstantMap (F := k) r
local notation "cut" n:arg => (etaleModuleInverseImage.{0,0} (Rₘ n) (phase)).obj (AS n)
local notation "sg" => DerivedCategory.Plus.singleFunctor _ 0
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor _ i

/-- Vanishing at a single precision for the Stacks direct image implies
vanishing for the corresponding level in the original order diagram. -/
theorem orderPhaseCompactLevel_zero (odd : ringChar k ≠ 2) (m d : ℕ)
    (zero : IsZero ((H (d : ℤ)).obj ((derivedLowerShriek.{0,0} h J (Rₘ m)).obj ((sg).obj (cut m))))) :
    IsZero ((fourierCompactModuleFunctor J.immersion (O) d).obj (((T) ⋙ (extendO)).obj (op m))) := by
  let R := Rₘ m
  let q := Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^m)
  let χ := orderTraceCharacterLevel ι ψ k m
  let G := ArtinSchreierTwist.characterSheaf r (Stacks.ArtinSchreier.etale_ring k r) χ
  let HC := fourierCompactModuleFunctor J.immersion (O) d
  let H' := fourierCompactModuleFunctor J.immersion R d
  let orig := Functor.isoWhiskerRight (traceCoordinateTowerIso k r odd).symm (extendO) ≪≫
    traceOrderDiagramIso ι ψ k r
  let liftG := (multiplierPhaseCharacterIso χ B o r (Stacks.ArtinSchreier.etale_ring k r)).some
  let cmp := EndpointOrthogonality.compactLinearCoordinates R Ω h J d G
  let V := (derivedLowerShriek.{0,0} h J R).obj ((sg).obj (cut m))
  let Γ := etaleModuleGlobalSections.{0,0} R (Spec (.of Ω))
  have z := (Γ.map_isZero zero).of_iso (etaleModuleDerivedGlobalSectionsHomologyIsoOfIsSepClosed Ω R V d)
  let eq := (compactlySupportedCohomologyGroup.{0,0} Ω h J R (d : ℤ)).mapIso ((sg).mapIso liftG)
  have z' : IsZero (H'.obj G) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    exact @Function.Injective.subsingleton _ _ _ cmp.injective (ModuleCat.isZero_iff_subsingleton.mp (z.of_iso eq))
  let a := (compactRestrictionNatIso q J.immersion d).app G
  exact (((ModuleCat.restrictScalars q).map_isZero z').of_iso a.symm).of_iso (HC.mapIso (orig.app (op m)))
end Coefficients

variable {k : Type} [Field k] [Fintype k] {n : ℕ}
    (Q F : Poly k (n+1)) (v : Vec k n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
local notation "Ω" => Alg k
local notation "Q₀" => geometric Q
local notation "F₀" => geometric F
local notation "v₀" => extendVec (algebraMap k Ω) v
local notation "P₀" => ProjectivePencil.quadricCubic (Q₀) (F₀) (v₀) (hq.map _) (hf.map _)
local notation "j₀" => ProjectivePencil.affineChartOpenImmersion (Q₀) (F₀) (v₀) (hq.map _) (hf.map _)
local notation "g₀" => Spec.algebraMap Ω (Polynomial Ω)
local notation "f₀" => (P₀).projection
local notation "A₀" => Poly Ω n ⧸ affineChartIdeal (Q₀) (F₀)
local notation "r₀" => Ideal.Quotient.mk (affineChartIdeal (Q₀) (F₀)) (geometric (linForm v))
local notation "u₀" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k Ω)))
local notation "t₀" => affineChartPhaseMap Q F v
variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (B : BigEtaleSite.{0})
  (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "Rₘ" m:arg => characterOrderLevel ι ψ m
local notation "AS" m:arg => affineLineArtinSchreierSheaf k (Rₘ m) (orderTraceCharacterLevel ι ψ k m) B o
local notation "sg" => DerivedCategory.Plus.singleFunctor _ 0
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor _ i

/-- Finite-order vanishing on the open immersion in the proper pencil
implies vanishing of the rational group on the original chart. -/
theorem pencilChartCompact_of_properPhase (odd : ringChar k ≠ 2) (M : CompactificationOf (Over.mk ((f₀) ≫ (g₀)))) (d : ℕ)
    (van : ∀ m : ℕ, IsZero ((H (d : ℤ)).obj
      ((derivedLowerShriek.{0,0} ((j₀) ≫ (f₀) ≫ (g₀)) (M.restrictOpen (j₀)) (Rₘ m)).obj
        ((sg).obj ((etaleModuleInverseImage.{0,0} (Rₘ m) ((t₀) ≫ (u₀))).obj (AS m)))))) :
    IsZero (pencilChartCompact Q F v hq hf odd ι ψ d) := by
  classical
  by_cases pt : (pencilChartDomain Q F).Nonempty
  case neg =>
    simpa only [pencilChartCompact,geometricPolynomialCompactModule,dite_eq_right pt] using isZero_zero (ModuleCat.{0} Coeff)
  have hx : pt.choose ∈ zeroLocus Ω (affineChartIdeal (Q₀) (F₀)) := by
    rw [pencilChart_zeroLocus]
    exact pt.choose_spec
  let ev : (A₀) →+* Ω := Ideal.Quotient.lift (affineChartIdeal (Q₀) (F₀))
    (aeval (R := Ω) pt.choose).toRingHom (fun z hz ↦ (mem_zeroLocus_iff.mp hx) z hz)
  have : Nontrivial A₀ := ev.domain_nontrivial
  let := ((algebraMap Ω A₀).comp (algebraMap k Ω)).toAlgebra
  let J := M.restrictOpen (j₀)
  have structureMap : (j₀) ≫ (f₀) ≫ (g₀) = Spec.algebraMap Ω A₀ := by
    rw [← Category.assoc,ProjectivePencil.affineChartOpenImmersion_phase]
    exact affineChartPhaseMap_over Q F v
  let C := TauCeti.Compactification.ofHom J.immersion J.toBase (J.immersion_toBase.trans structureMap)
  let π := (characterOrderMap ι ψ).toRingHom
  let O := ↥(characterOrder ι ψ)
  let D := fourierIntegralLevelDiagram (k := k) (r₀)
  let E := extendCoeff (Spec (.of A₀)) π
  let H' := fourierCompactModuleFunctor J.immersion O d
  let H₀ := fourierCompactModuleFunctor J.immersion (Integral k) d
  have phase : multiplierConstantMap (F := k) (r₀) = (t₀) ≫ (u₀) := by
    unfold multiplierConstantMap affineChartPhaseMap
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      simp [RingHom.comp_apply, Polynomial.eval₂_C]
      rfl
    · have hl : geometric (linForm v) = linForm (v₀) := polarFrequency_extend _ _
      change Polynomial.eval₂ _ _ Polynomial.X = (Ideal.Quotient.mk _) (Polynomial.eval₂ _ _ (Polynomial.map _ Polynomial.X))
      rw [Polynomial.map_X,Polynomial.eval₂_X,Polynomial.eval₂_X,hl]
  have kill (m : ℕᵒᵖ) : IsZero (H'.obj ((D ⋙ E).obj m)) := by
    apply orderPhaseCompactLevel_zero ι ψ (r₀) ((j₀) ≫ (f₀) ≫ (g₀)) J B o odd m.unop d
    rw [phase]
    exact van _
  obtain ⟨s,hs⟩ := characterOrder_linearSection ι ψ odd
  let move := characterOrderLimitIso ι ψ odd (D ⋙ H₀)
  let split := Functor.isoWhiskerLeft D (splitCompactExtensionIso π J.immersion d s hs)
  let scalar := ModuleCat.extendScalars (characterOrder ι ψ).val.toRingHom
  let e := (pencilChartCompact_onAffine Q F v hq hf pt C odd ι ψ d).some ≪≫ move ≪≫
    scalar.mapIso (lim.mapIso split.symm)
  exact (scalar.map_isZero (isZero_limit_of_forall_isZero _ kill)).of_iso e

section RowConditions
open MonoidalCategory
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
variable {K : Type} [Field K] [Algebra k K] {X Z U : Scheme.{0}}
local notation "line" => Spec (.of (Polynomial K))
local notation "g" => Spec.algebraMap K (Polynomial K)
variable (f : X ⟶ Spec (.of (Polynomial K))) (L : CompactificationOf (Over.mk (Spec.algebraMap K (Polynomial K))))
    (iU : U ⟶ Spec (.of (Polynomial K))) [IsOpenImmersion iU]
local notation "u" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
local notation "Fq" m:arg q:arg => (H (q : ℤ)).obj ((etaleModuleDerivedDirectImage.{0,0} (Rₘ m) f).obj
  ((sg).obj (𝟙_ _)))
local notation "N" m:arg => (etaleModuleInverseImage.{0,0} (Rₘ m) (u)).obj (AS m)
local notation "pb" m:arg => etaleModuleInverseImage.{0,0} (Rₘ m) (g)
local notation "G₀" m:arg => EtaleModules.{0,0} (Rₘ m) (Spec (.of K))

/-- The three ordinary proper direct image conditions at one precision. -/
def ProperPencilRowConditions (m c : ℕ) : Prop :=
  (∀ q : ℕ, q+1 = c → IsZero ((H 2).obj ((derivedLowerShriek.{0,0} (g) L (Rₘ m)).obj
    ((sg).obj ((Fq m q) ⊗ (N m)))))) ∧
  (∃ (G : G₀ m) (a : Fq m c ⟶ (pb m).obj G), IsConstructibleEtaleModule (Rₘ m) G ∧
    Epi a ∧ IsIso ((etaleModuleRestriction.{0,0} (Rₘ m) iU).map a)) ∧
  ∀ q : ℕ, c < q → ∃ G : G₀ m, IsConstructibleEtaleModule (Rₘ m) G ∧ Nonempty ((Fq m q) ≅ (pb m).obj G)
end RowConditions

/-- A single critical quotient, constancy above it, and one degree-two
vanishing below it at each precision give the rational Katz cutoff. -/
theorem pencilChartCompact_of_properRows (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (M : CompactificationOf (Over.mk ((f₀) ≫ (g₀)))) (L : CompactificationOf (Over.mk (g₀)))
    (c : ℕ) {Z U : Scheme.{0}} (i : Z ⟶ Spec (.of (Polynomial Ω))) [IsClosedImmersion i] [IsFinite (i ≫ (g₀))]
    (u : U ⟶ Spec (.of (Polynomial Ω))) [IsOpenImmersion u] (boundary : Set.range u.base = (Set.range i.base)ᶜ)
    (rows : ∀ m : ℕ, ProperPencilRowConditions ι ψ B o (f₀) L u m c) (d : ℕ) (hd : c < d) :
    IsZero (pencilChartCompact Q F v hq hf odd ι ψ d) := by
  apply pencilChartCompact_of_properPhase Q F v hq hf ι ψ B o odd M d
  intro m
  exact ProjectivePencil.affineChartPhase_highDegree (Q₀) (F₀) (v₀) (hq.map _) (hf.map _)
    ι ψ m odd nt B o M L c i u boundary (rows m).1 (rows m).2.1 (rows m).2.2 d hd

end DimensionGrowth.Katz
