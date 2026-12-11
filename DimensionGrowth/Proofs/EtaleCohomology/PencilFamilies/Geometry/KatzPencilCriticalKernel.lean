/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilProperIntegral
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LocallyConstantUnibranch
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModules
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.ConnectingMapCompatibility
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.InducedCompactification
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules

/-! Compact integration of a finite character on the parameter line.
If a coefficient sheaf maps onto a constant one with kernel supported on a
finite subscheme, its twisted integral is the degree-zero direct image of
the twisted kernel. This is the critical row in Katz's pencil argument. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Katz.ProjectivePencil
open BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  Functor.commShiftRightDerivedFunctorPlus Functor.isTriangulated_rightDerivedFunctorPlus
  moduleCat_hasLimitsOfSize SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (m : ℕ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "Y" => Spec (.of (Polynomial K))
local notation "g" => Spec.algebraMap K (Polynomial K)
local notation "u" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
local notation "Rₘ" => characterOrderLevel ι ψ m
local notation "pb" f:arg => etaleModuleInverseImage.{0,0} (Rₘ) f
local notation "pf" f:arg => etaleModuleDirectImage.{0,0} (Rₘ) f
local notation "N" => (pb (u)).obj (affineLineArtinSchreierSheaf k (Rₘ) (orderTraceCharacterLevel ι ψ k m) B o)
local notation "sg" => DerivedCategory.Plus.singleFunctor _ 0
variable (j : CompactificationOf (Over.mk (Spec.algebraMap K (Polynomial K))))
local notation "H" => derivedLowerShriek.{0,0} (g) j (Rₘ)

include odd nt j in
theorem parameterConstantTwist_zero (G : EtaleModules.{0,0} (Rₘ) (Spec (.of K)))
    (hG : IsConstructibleEtaleModule (Rₘ) G) :
    IsZero ((H).obj ((sg).obj (((pb (g)).obj G) ⊗ (N)))) := by
  let sq := TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial k K
  let j₀ : CompactificationOf (Over.mk (affineLineStructureMap k)) := Nonempty.some IsCofiltered.nonempty
  have h := isZero_derivedLowerShriek_inverseImage_tensor_affineLineArtinSchreierSheaf k (Rₘ)
    (orderTraceCharacterLevel ι ψ k m) B o (orderTraceCharacterLevel_sum ι ψ k m nt)
    (orderTraceLevel_cardUnit ι ψ k m odd) j₀ (Spec.algebraMap k K) sq G
    (finite_globalSections_inverseImage_of_isConstructible (Rₘ) hG)
  let L := (sg).obj (((pb (g)).obj G) ⊗ (N))
  exact h.of_iso ((derivedLowerShriekCompactificationIso (g) j (j₀.baseChange sq) (Rₘ)).app
    ⟨L,isTorsionPlus_of_finite (Rₘ) _ _⟩)

include odd nt j in
/-- At the surjective specialization threshold the signed compact complex
is the finite punctual kernel in degree zero, including its coefficient
on each point. Both finite morphisms may have nonreduced source. -/
theorem parameterPunctualKernel_integral {Z : Scheme.{0}} (i : Z ⟶ (Y))
    [IsFinite i] [IsFinite (i ≫ (g))]
    (C : ShortComplex (EtaleModules.{0,0} (Rₘ) (Y))) (ex : C.ShortExact)
    (M : EtaleModules.{0,0} (Rₘ) Z) (ker : C.X₁ ≅ (pf i).obj M)
    (G : EtaleModules.{0,0} (Rₘ) (Spec (.of K))) (hG : IsConstructibleEtaleModule (Rₘ) G)
    (quot : C.X₃ ≅ (pb (g)).obj G) :
    Nonempty ((H).obj ((sg).obj (C.X₂ ⊗ (N))) ≅
      (sg).obj ((pf (i ≫ (g))).obj (M ⊗ (pb i).obj (N)))) := by
  let T := MonoidalCategory.tensorRight (N)
  let eff := parameterCharacter_lisse (K := K) ι ψ m B o
  have ht := isExactTensorRight_of_isLocallyFreeEtaleModule eff
  have := ht.1
  have := ht.2.1
  have := ht.2.2
  let tri := Stacks.Cohomology.BaseChange.singleTrianglePlus (ex.map_of_exact T)
  have dist := (H).map_distinguished tri (Stacks.DerivedIndexing.singleTrianglePlus_distinguished _)
  have van := parameterConstantTwist_zero ι ψ m odd nt B o j G hG
  have : IsIso (((H).mapTriangle.obj tri).mor₁) :=
    (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ dist).mp
      (van.of_iso ((H).mapIso ((sg).mapIso (T.mapIso quot))))
  let M' := M ⊗ (pb i).obj (N)
  let toKernel : T.obj C.X₁ ≅ (pf i).obj M' := T.mapIso ker ≪≫
    ((etaleModuleDirectImageProjectionIso i (N) eff).app M).symm
  let comp := i ≫ (g)
  let jZ := CompactificationOf.ofProper comp
  let tr := (derivedLowerShriekCompDirectImageIsoOfIsFinite (Rₘ) i (g) j jZ).app
    ⟨(sg).obj M',isTorsionPlus_of_finite (Rₘ) _ _⟩
  exact ⟨(asIso (((H).mapTriangle.obj tri).mor₁)).symm ≪≫ (H).mapIso ((sg).mapIso toKernel ≪≫
    (Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso (pf i) 0).app M') ≪≫ tr.symm ≪≫
    (derivedLowerShriekOfProperIso (Rₘ) comp).app _ ≪≫
    ((Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso (pf comp) 0).app M').symm⟩

include odd nt j in
/-- The restriction of the specialization morphism to the regular open
determines the kernel on the exceptional finite scheme. -/
theorem parameterSurjectiveRow_integral {Z U : Scheme.{0}} (i : Z ⟶ (Y))
    [IsClosedImmersion i] [IsFinite (i ≫ (g))] (u₀ : U ⟶ (Y)) [IsOpenImmersion u₀]
    (complement : Set.range u₀.base = (Set.range i.base)ᶜ)
    (F : EtaleModules.{0,0} (Rₘ) (Y)) (G : EtaleModules.{0,0} (Rₘ) (Spec (.of K)))
    (hG : IsConstructibleEtaleModule (Rₘ) G) (a : F ⟶ (pb (g)).obj G) [Epi a]
    [IsIso ((etaleModuleRestriction.{0,0} (Rₘ) u₀).map a)] :
    Nonempty ((H).obj ((sg).obj (F ⊗ (N))) ≅
      (sg).obj ((pf (i ≫ (g))).obj (((pb i).obj (kernel a)) ⊗ (pb i).obj (N)))) := by
  let C := ShortComplex.mk (kernel.ι a) a (kernel.condition a)
  have ex : C.ShortExact := { exact := C.exact_of_f_is_kernel (kernelIsKernel a)
                              mono_f := inferInstanceAs (Mono (kernel.ι a))
                              epi_g := inferInstanceAs (Epi a) }
  let J := etaleModuleRestriction.{0,0} (Rₘ) u₀
  let := etaleModuleRestriction_preservesFiniteLimits (Rₘ) u₀
  let := etaleModuleRestriction_preservesFiniteColimits (Rₘ) u₀
  have kerZero : IsZero (J.obj (kernel a)) := (ex.map_of_exact J).isIso_g_iff.mp (inferInstanceAs (IsIso (J.map a)))
  have := isIso_etaleModuleInverseImageAdj_unit_app_of_isZero (Rₘ) i u₀ complement (kernel a) kerZero
  exact parameterPunctualKernel_integral ι ψ m odd nt B o j i C ex _ (asIso ((etaleModuleInverseImageAdj.{0,0} (Rₘ) i).unit.app (kernel a))) G hG (Iso.refl _)

end DimensionGrowth.Katz.ProjectivePencil
