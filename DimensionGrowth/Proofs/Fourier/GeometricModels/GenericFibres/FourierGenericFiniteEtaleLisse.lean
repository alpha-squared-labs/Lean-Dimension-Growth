/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOrderLocalLine
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedChartCodimension
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderDiagramPullback
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleConstructibleStalkRank
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.StalkComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierClosedTransform
import TauCeti.CategoryTheory.Sites.LocallyConstant.Tensor

/-! Relative compact cohomology on a chart finite étale over the parameter
stratum. The coefficient is the original Artin–Schreier line tensored with
the coefficient reduction of the quadratic Kummer line. The direct image
is locally constant on the whole stratum at every finite precision. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist Stacks.ConstantSheaf MonoidalCategory
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory
  sliceDense sliceSheafify sliceLocallyBijective
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {k A R Λ : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    [CommRing R] [CommRing Λ] (q : R →+* Λ) (u : A)
    (et : Algebra.Etale A (KummerSign.Cover u)) (r : A) (χ : AddChar k Λ)
local notation "sourceScheme" => Spec (.of A)
local notation "additive" => characterSheaf r (finiteEtale_fibre k A r).1 χ
local notation "signLine" => (extendCoeff (sourceScheme) q).obj (KummerSign.signSheaf u et R)
local notation "lift" => sheafCompose (sourceScheme).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} Λ)

omit [Nontrivial A] in
/-- Extending scalars preserves a locally trivial rank-one coefficient.
A trivialization on each member of the original covering extends to the
same cover with the new coefficient ring. -/
private theorem extendLine (T : Sheaf (sourceScheme).smallEtaleTopology (ModuleCat.{0} R))
    (loc : T.IsLocallyConstantIn (sourceScheme).smallEtaleTopology
      (fun E ↦ Nonempty (E ≅ ModuleCat.of R R))) :
    ((extendCoeff (sourceScheme) q).obj T).IsLocallyConstantIn (sourceScheme).smallEtaleTopology
      (fun E ↦ Nonempty (E ≅ ModuleCat.of Λ Λ)) := by
  let P (E : ModuleCat.{0} R) := Nonempty (E ≅ ModuleCat.of R R)
  let Q (E : ModuleCat.{0} Λ) := Nonempty (E ≅ ModuleCat.of Λ Λ)

  apply (((extendCoeff (sourceScheme) q).obj T).isLocallyConstantIn_iff Q).mpr
  intro W
  apply (sourceScheme).smallEtaleTopology.superset_covering _ ((T.isLocallyConstantIn_iff P).mp loc W)
  intro Z g hg
  obtain ⟨E,⟨b⟩,⟨e⟩⟩ := (locallyConstantSieve_arithmetic _ T P g).mp hg
  let E₀ := ModuleCat.extendScalars.{0,0,0} q
  let M := ModuleCat.of R R
  let c := extendSheafification (X:=Z.left) q ((Functor.const _).obj M) ≪≫
    (presheafToSheaf Z.left.smallEtaleTopology (ModuleCat.{0} Λ)).mapIso ((Functor.compConstIso _ E₀).symm.app M)
  exact (locallyConstantSieve_arithmetic _ ((extendCoeff (sourceScheme) q).obj T) Q g).mpr ⟨_,⟨Iso.refl _⟩,
    ⟨(BettiPhaseGraph.extendCoeffPullbackIso Z.hom q).app T ≪≫ (extendCoeff Z.left q).mapIso
      (e ≪≫ (constantSheaf _ _).mapIso b) ≪≫ c ≪≫
      (constantSheaf _ _).mapIso (Functor.Monoidal.εIso E₀).symm⟩⟩

/-- The varying signed character over the actual coefficient ring, with
its original tensor product and its monodromy. -/
def finiteEtaleSignedCoefficient : EtaleModules.{0,0} Λ (sourceScheme) :=
  (lift).obj ((additive) ⊗ (signLine))

local notation "F" => finiteEtaleSignedCoefficient q u et r χ

/-- Finite local trivializations of the original two factors make their
tensor a finite-type locally constant sheaf. -/
theorem finiteEtaleSignedCoefficient_lisse (unit : IsUnit u) (two : IsUnit (2:A)) :
    IsFiniteTypeLocallyConstant Λ (sourceScheme).smallEtaleTopology (F) := by
  apply Deligne.liftedModule_finiteTypeLocallyConstant
  apply Sheaf.IsLocallyConstantIn.tensor (R := ModuleCat.isFG Λ)
    (fun (E G : ModuleCat.{0} Λ) (_ : Module.Finite Λ E) (_ : Module.Finite Λ G) ↦
      show ModuleCat.isFG Λ (E ⊗ G) from inferInstanceAs (Module.Finite Λ (TensorProduct Λ E G)))
    (characterSheaf_isLocallyConstant r (finiteEtale_fibre k A r).1 χ)
  exact (extendLine q _ (KummerSign.signSheaf_isLocallyLine (R:=R) u et unit two)).mono
    (fun _ ⟨e⟩ ↦ Module.Finite.equiv e.symm.toLinearEquiv)

local instance : PreservesColimitsOfSize.{0,0} (ModuleCat.uliftFunctor.{1,0} Λ) where
  preservesColimitsOfShape := ModuleCat.uliftFunctor_preservesColimitsOfShape Λ _

/-- Every geometric input stalk is a free module of rank one. The
trivialization can depend on the point and retains the signed monodromy. -/
theorem finiteEtaleSignedCoefficient_stalkLine (unit : IsUnit u) (two : IsUnit (2:A))
    (s : GeometricPoint (sourceScheme)) :
    Nonempty (((Scheme.pointSmallEtale s.hom).sheafFiber (A := ModuleCat.{1} Λ)).obj (F) ≃ₗ[Λ] Λ) := by
  let Φ := Scheme.pointSmallEtale s.hom
  obtain ⟨M,⟨a⟩,⟨ea⟩⟩ := (characterSheaf_isLocallyLine r (finiteEtale_fibre k A r).1 χ).exists_sheafFiber_iso Φ
  obtain ⟨N,⟨b⟩,⟨eb⟩⟩ := (extendLine q _ (KummerSign.signSheaf_isLocallyLine (R:=R) u et unit two)).exists_sheafFiber_iso Φ
  let T := (additive) ⊗ (signLine)
  let e := (Functor.Monoidal.μIso (Φ.sheafFiber (A := ModuleCat.{0} Λ)) (additive) (signLine)).symm ≪≫
    ((ea ≪≫ a) ⊗ᵢ (eb ≪≫ b)) ≪≫ ρ_ (ModuleCat.of Λ Λ)
  exact ⟨((Φ.sheafFiberCompIso (ModuleCat.uliftFunctor.{1,0} Λ)).app T).toLinearEquiv.trans
    (ULift.moduleEquiv.trans e.toLinearEquiv)⟩

variable {Y : Scheme.{0}} (π : Spec (.of A) ⟶ Y) [IsFinite π]

/-- Compact direct image of the signed coefficient in degree zero. -/
abbrev finiteSignedCompact : DerivedCategory.Plus (EtaleModules.{0,0} Λ Y) :=
  (derivedLowerShriek.{0,0} π (CompactificationOf.ofProper π) Λ).obj
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (finiteEtaleSignedCoefficient q u et r χ))

local notation "H" d:arg => (DerivedCategory.Plus.homologyFunctor _ d).obj
  (finiteSignedCompact q u et r χ π)

/-- For a finite chart the entire compact direct image is the ordinary
direct image in degree zero. -/
def finiteSignedCompactIso :
    finiteSignedCompact q u et r χ π ≅ (DerivedCategory.Plus.singleFunctor _ 0).obj
      ((Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} Λ π).obj (finiteEtaleSignedCoefficient q u et r χ)) :=
  (derivedLowerShriekOfProperIso Λ π).app _ ≪≫
    ((Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso
      (Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} Λ π) 0).app (F)).symm

/-- Finite étaleness of the chart, together with the coefficient
trivializations, proves lissity of actual compact cohomology in degree zero.
All other cohomology sheaves vanish already for finite charts. -/
theorem finiteEtaleSignedCompact_lisse [Etale π] (unit : IsUnit u) (two : IsUnit (2:A)) :
    IsFiniteTypeLocallyConstant Λ Y.smallEtaleTopology (H 0) ∧
      ∀ i : ℤ, i ≠ 0 → IsZero (H i) := by
  let e := finiteSignedCompactIso q u et r χ π
  refine ⟨?_,fun i hi ↦ ?_⟩
  · have h := isFiniteTypeLocallyConstant_finiteEtalePushforward_modules.{0,0,0} π Λ _
      (finiteEtaleSignedCoefficient_lisse q u et r χ unit two)
    exact isFiniteTypeLocallyConstant_congr _ Λ
      ((DerivedCategory.Plus.homologyFunctor _ 0).mapIso e ≪≫
        Stacks.DerivedCategoryPlus.homologySingleFunctorIso 0 _).symm h
  · apply IsZero.of_iso _ ((DerivedCategory.Plus.homologyFunctor _ i).mapIso e)
    rcases lt_or_gt_of_ne hi with lo|high
    · exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 i lo
    · exact DerivedCategory.Plus.isZero_homology_of_isLE _ 0 i high

end DimensionGrowth.Fourier
