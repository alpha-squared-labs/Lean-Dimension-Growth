/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionCompactGysin
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionFibres
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ProperBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperFrobeniusLeray
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray

/-! Restriction of the total-space Gysin triangle to any geometric parameter.
Its compact end terms compute the cohomology of the actual fibres. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.TopTruncationExt
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Functor.commShiftRightDerivedFunctorPlus Functor.isTriangulated_rightDerivedFunctorPlus
attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option quotPrecheck false

variable (R : Type) [CommRing R]
variable {X Y : Scheme.{0}} {K : Type} [Field K] (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
    (g : Spec (.of K) ⟶ Y)
local notation "H" n:arg => DerivedCategory.Plus.homologyFunctor _ n
local notation "pull" v:arg => etaleModuleDerivedInverseImagePlus.{0,0} R v
local notation "gam" => etaleModuleDerivedGlobalSections.{0,0} R (Spec (.of K))
local notation "S" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)

abbrev parameterCompactComplex :=
  derivedLowerShriek.{0,0} f j R ⋙ (pull g) ⋙ (gam)

/-- Proper base change for compact supports identifies specialization of
the total family's compact complex with the genuine fibre compact group. -/
def parameterCompactGroupIso (M : DerivedCategory.Plus (EtaleModules.{0,0} R X))
    (tor : isTorsionPlus R X M) (q : ℤ) :
    (H q).obj ((parameterCompactComplex R f j g).obj M) ≅ compactFibreGroup R f j g M q := by
  let sq := IsPullback.of_hasPullback f g
  have := isIso_derivedLowerShriekBaseChange_app R sq j M tor
  exact ((gam) ⋙ (H q)).mapIso (asIso ((derivedLowerShriekBaseChange.{0,0} R sq j).app M))

/-- On a fibre, the restriction of a sheaf placed in degree zero is the
degree-zero complex of the geometric inverse image of the sheaf itself. -/
def compactFibreSingleIso (M : EtaleModules.{0,0} R X) (q : ℤ) :
    compactFibreGroup R f j g ((S).obj M) q ≅
      (compactlySupportedCohomologyGroup.{0,0} K (pullback.snd f g)
        (j.baseChange (IsPullback.of_hasPullback f g)) R q).obj
          ((S).obj ((etaleModuleInverseImage.{0,0} R (pullback.fst f g)).obj M)) :=
  (compactlySupportedCohomologyGroup.{0,0} K (pullback.snd f g) _ R q).mapIso
    (DerivedCategory.Plus.ι.preimageIso (((etaleModuleInverseImage.{0,0} R (pullback.fst f g)).mapDerivedCategorySingleFunctor 0).app M))

section Gysin
variable {Z U : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (b : U ⟶ X) [IsOpenImmersion b]
  (hbi : Set.range b.base = (Set.range i.base)ᶜ) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  (p : X ⟶ Spec (.of Ω)) (d : ℕ) [SmoothOfRelativeDimension (d+1) p]
  [SmoothOfRelativeDimension d (i ≫ p)] [CompactSpace Z] [CompactSpace Y] [QuasiSeparatedSpace Y]
  (jZ : CompactificationOf (Over.mk (i ≫ f))) (N : ℕ) [NeZero N] (hN : IsUnit (N:Ω))
local notation "Λ" => ZMod N
local notation "A" F:arg => (etaleModuleInverseImage.{0,0} (Λ) i).obj F
local notation "V" F:arg => (etaleModuleDirectImage.{0,0} (Λ) b).rightDerivedFunctorPlus.obj
    ((S).obj ((etaleModuleRestriction.{0,0} (Λ) b).obj F))

include hbi p d hN in
theorem compactFibreSurjection_of_relativeVanishing (F : EtaleModules.{0,0} (Λ) X)
    (hf : Stacks.ConstantSheaf.IsLocallyConstantWith (Λ) X.smallEtaleTopology
      (fun E ↦ Module.Free (Λ) E ∧ Module.Finite (Λ) E) F) (q : ℤ)
    (hz : IsZero (compactFibreGroup (Λ) f j g (V F) (2+q))) :
    ∃ t : compactFibreGroup (Λ) (i ≫ f) jZ g ((S).obj (A F)) q ⟶
      compactFibreGroup (Λ) f j g ((S).obj F) (2+q), Function.Surjective t := by
  let Rf := parameterCompactComplex (Λ) f j g ⋙ DerivedCategory.Plus.ι
  let Hq := DerivedCategory.homologyFunctor (ModuleCat.{1} (Λ)) q
  let Rg := etaleModuleDerivedInverseImagePlus.{0,0} (Λ) g ⋙ etaleModuleDerivedGlobalSections.{0,0} (Λ) _
  let e (M : DerivedCategory.Plus (EtaleModules.{0,0} (Λ) X)) (n : ℤ) :=
    parameterCompactGroupIso (Λ) f j g M (isTorsionPlus_of_finite (Λ) _ M) n
  obtain ⟨σ,u,v,hT⟩ := exists_smoothDivisorGysinTriangleModulus b i hbi N hN p d F hf
  let T := Triangle.mk (extPlus σ) u v
  let shift (M : DerivedCategory.Plus (EtaleModules.{0,0} (Λ) X)) :=
    Hq.mapIso ((Rf.commShiftIso (2:ℤ)).app M) ≪≫
      ((DerivedCategory.homologyFunctor _ 0).shiftIso (2:ℤ) q (2+q) rfl).app (Rf.obj M)
  have z : IsZero (Hq.obj (Rf.obj ((V F)⟦(2:ℤ)⟧))) := hz.of_iso (shift (V F) ≪≫ e (V F) (2+q))
  have : Epi (Hq.map (Rf.map (extPlus σ))) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff (Rf.mapTriangle.obj T)
      (Rf.map_distinguished T hT) q).2 (z.eq_of_tgt _ _)
  let left := (parameterCompactGroupIso (Λ) (i ≫ f) jZ g ((S).obj (A F))
      (isTorsionPlus_of_finite (Λ) _ _) q).symm ≪≫
    (Rg ⋙ (H q)).mapIso (nonempty_compactClosedSingleIso (Λ) i f j jZ (A F) (isTorsionPlus_of_finite (Λ) _ _)).some
  let right := shift ((S).obj F) ≪≫ e ((S).obj F) (2+q)
  exact ⟨left.hom ≫ Hq.map (Rf.map (extPlus σ)) ≫ right.hom, (ModuleCat.epi_iff_surjective _).mp inferInstance⟩

end Gysin
end DimensionGrowth.BettiPhaseGraph.GenericFlag
