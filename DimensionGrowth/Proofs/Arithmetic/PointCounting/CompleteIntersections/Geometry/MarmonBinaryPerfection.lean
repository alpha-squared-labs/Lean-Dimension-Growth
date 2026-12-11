/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonConstantTowerFibre
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportPerfectReduction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleRestrictScalarsCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleExtRestriction
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafForgetAbelian
import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianUnivLE
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicVanishingAbsolute
import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricAffineVanishing

/-! The two-torsion of every finite level of the constant tower is the
same constant binary line, also after geometric base change. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Frobenius StacksDraft.Perfect
namespace DimensionGrowth.Marmon
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

local notation "R_" a => ZMod (2^(a+1))
local notation "Ab" => AddCommGrpCat.{1}
local notation "C_" R:arg => AddCommGrpCat.of (ULift.{1} R)
local instance (Y : Scheme.{0}) : HasSheafify Y.smallEtaleTopology Ab :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance (Y : Scheme.{0}) : HasExt.{1} (Sheaf Y.smallEtaleTopology Ab) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} Y.smallEtaleTopology Ab
  have := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} Y.smallEtaleTopology Ab
  exact hasExt_of_enoughInjectives.{1} _
local instance (Y : Scheme.{0}) : EnoughInjectives (EtaleModules.{0,0} (ZMod 2) Y) :=
  etaleModules_enoughInjectives.{0,0} (ZMod 2) Y

private def binaryInclusion (a : ℕ) : ZMod 2 →+ R_ a :=
  ZMod.lift 2 ⟨(AddMonoidHom.mulLeft ((2 : R_ a)^a)).comp (Int.castAddHom _), by
    change (2 : R_ a)^a * (2 : ℤ) = 0
    rw [Int.cast_ofNat, ← pow_succ]
    exact_mod_cast ZMod.natCast_self (2^(a+1))⟩

private theorem binaryInclusion_cast (a : ℕ) (z : ℤ) :
    binaryInclusion a (z : ZMod 2) = (2 : R_ a)^a * z := ZMod.lift_coe 2 _ z

/-- Multiplication by `2^a` identifies the binary line with the kernel
of multiplication by two in the cyclic group of order `2^(a+1)`. -/
private def binaryKernelIso (a : ℕ) :
    kernel (2 • 𝟙 (C_ (R_ a))) ≅ C_ (ZMod 2) := by
  let u := binaryInclusion a
  let t := (2 • 𝟙 (C_ (R_ a))).hom
  let f : (C_ (ZMod 2)) →+ t.ker :=
    (((AddEquiv.ulift.symm.toAddMonoidHom.comp u).comp AddEquiv.ulift.toAddMonoidHom)).codRestrict t.ker
      (fun x ↦ by
        change (2 : ℕ) • (ULift.up (u x.down) : ULift.{1} (R_ a)) = 0
        apply ULift.ext
        change (2 : ℕ) • u x.down = 0
        rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero])
  refine AddCommGrpCat.kernelIsoKer _ ≪≫ (AddEquiv.ofBijective f ⟨?_,?_⟩).symm.toAddCommGrpIso
  · apply (injective_iff_map_eq_zero f).2
    rintro ⟨x⟩ hx
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
    have hz : binaryInclusion a (z : ZMod 2) = 0 := congrArg (fun y : t.ker ↦ y.val.down) hx
    rw [binaryInclusion_cast, ← Int.cast_ofNat, ← Int.cast_pow, ← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_ofNat, pow_succ] at hz
    apply ULift.ext
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mpr
      ((mul_dvd_mul_iff_left (pow_ne_zero a (by decide : (2 : ℤ) ≠ 0))).mp hz)
  · rintro ⟨⟨x⟩,hx⟩
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
    have hz : (2 : R_ a) * (z : R_ a) = 0 := by
      have h : (2 : ℕ) • (z : R_ a) = 0 := congrArg ULift.down hx
      simpa only [two_nsmul, two_mul] using h
    rw [← Int.cast_ofNat, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow,
      Nat.cast_ofNat, pow_succ', mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)] at hz
    obtain ⟨v,rfl⟩ := hz
    refine ⟨⟨(v : ZMod 2)⟩, Subtype.ext (ULift.ext ?_)⟩
    exact (binaryInclusion_cast a v).trans (by push_cast; rfl)

/-- The coextension to binary coefficients of a constant cyclic level
has the same constant binary underlying abelian sheaf at every precision. -/
@[no_expose] def binaryReductionSheafIso {Y : Scheme.{0}} (a : ℕ) (F : EtaleModules.{0,0} (R_ a) Y)
    (e : (etaleModuleUnderlyingAbelian Y (R_ a)).obj F ≅
      (constantSheaf Y.smallEtaleTopology Ab).obj (C_ (R_ a))) :
    (etaleModuleUnderlyingAbelian Y (ZMod 2)).obj ((etaleModuleCoextendScalars (torsionCoeff 2 (a+1)) Y).obj F) ≅
      (constantSheaf Y.smallEtaleTopology Ab).obj (C_ (ZMod 2)) := by
  let U := etaleModuleUnderlyingAbelian Y (R_ a)
  let C := constantSheaf Y.smallEtaleTopology Ab
  let n := 2 • 𝟙 (C_ (R_ a))
  have : PreservesFiniteLimits C := comp_preservesFiniteLimits (Functor.const _) (presheafToSheaf _ _)
  have h := (isTorsionKernel_etaleModuleTorsionι (hN := dvd_pow_self 2 (Nat.succ_ne_zero a)) F).map U
  exact h.isLimit.conePointUniqueUpToIso (kernelIsKernel (2 • 𝟙 (U.obj F))) ≪≫
    kernel.mapIso (2 • 𝟙 (U.obj F)) (C.map n) e e (by
    simp [n]) ≪≫
    (PreservesKernel.iso C n).symm ≪≫ C.mapIso (binaryKernelIso a)

variable (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj]
    {k K : Type} [Field k] [Field K] [Algebra k K] (f : X.obj ⟶ Spec (.of k)) [IsProper f]
local notation "j" => CompactificationOf.ofProper f
local notation "Y" => fieldBaseChange (Over.mk f) K
local notation "base" => fieldBaseChangeProj (Over.mk f) K
local notation "π" => pullback.snd f (specAlgebraMap k K)
local notation "F_" a => LAdicSheaf.etaleLevel B X 2 (LAdicSheaf.constantSystem B X 2) a
local notation "G_" a => (etaleModuleCoextendScalars.{0} (torsionCoeff 2 (a+1)) (Y)).obj
  ((etaleModuleInverseImage.{0,0} _ (base)).obj
    ((etaleModuleExtensionByZero.{0,0} _ (j).immersion).obj (F_ a)))

/-- After extension to the compactification and geometric base change,
the reduction of each original coefficient level is the binary line. -/
@[no_expose] def properConstantBinaryReduction (a : ℕ) :
    (etaleModuleUnderlyingAbelian (Y) (ZMod 2)).obj (G_ a) ≅
      (constantSheaf (Y).smallEtaleTopology Ab).obj (C_ (ZMod 2)) := by
  apply binaryReductionSheafIso
  let R := R_ a
  let M := ModuleCat.of R (ULift.{1} R)
  let U := etaleModuleUnderlyingAbelian (Y) R
  let P := etaleModuleInverseImage.{0,0} R (base)
  exact U.mapIso (P.mapIso ((etaleModuleExtensionByZeroIdIso.{0,0} R X.obj).app (F_ a) ≪≫
      constantTowerLevelIso B X a) ≪≫ (etaleModuleInverseImageConstantIso.{0,0} R (base)).app M) ≪≫
    (Stacks.ModuleCatLift.constantSheafForget₂Iso.{1} R (Y).smallEtaleTopology).app M

local notation "Hred" a:arg i:arg => (DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 2)) i).obj
  (derivedDirectImageSections (π) (ZMod 2) (G_ a))
local notation "binary" => (constantSheaf (Y).smallEtaleTopology Ab).obj (C_ (ZMod 2))

/-- The reduction used in the perfectness criterion computes ordinary
constant mod-two cohomology of this same geometric fibre. -/
@[no_expose] def properConstantReductionCohomology (a i : ℕ) :
    (Hred a (i : ℤ)) ≃+ Sheaf.H.{1} (binary) i :=
  (((DerivedCategory.homologyFunctor _ (i : ℤ)).mapIso
    (derivedDirectImageSectionsIsoDerivedGlobalSections (ZMod 2) (π) (G_ a))).toLinearEquiv.toAddEquiv).trans
    ((etaleModuleRightDerivedPlusIsoExt (ZMod 2) (Y) (G_ a) i).addCommGroupIsoToAddEquiv.trans
      ((extConstantAddEquivSheafH (Y) (G_ a) i).trans
        ((Sheaf.functorH.{1} (Y).smallEtaleTopology i).mapIso
          (properConstantBinaryReduction (K := K) B X f a)).addCommGroupIsoToAddEquiv))

/-- Finiteness only in degrees zero through twice the dimension of
the binary fibre suffices for perfection of every original level.
Geometric vanishing supplies the upper bound, including singular fibres. -/
theorem properConstantLevelsPerfect_of_binary [IsSepClosed K] [NeZero (2 : K)] (d : ℕ)
    (dim : topologicalKrullDim (Y) ≤ d) (fin : ∀ i ≤ 2*d, Finite (Sheaf.H.{1} (binary) i)) (a : ℕ) :
    IsPerfect (DerivedCategory.Plus.ι.obj (compactSupportFrobeniusCohomology.{0,0} (R_ a) f (j) K
      (LAdicSheaf.levelComplex B X 2 (LAdicSheaf.constantSystem B X 2) a))) := by
  have : CompactSpace (Y) := QuasiCompact.compactSpace_of_compactSpace (π)
  have : QuasiSeparatedSpace (Y) := quasiSeparatedSpace_of_quasiSeparated (π)
  have bound := fourierGeometricQcqsVanishing d (π) dim 1
  have high (i : ℕ) (hi : 2*d < i) : IsZero (Hred a (i : ℤ)) := by
    have : Subsingleton (Sheaf.H.{1} (binary) i) := bound (binary)
      (by simpa only [pow_one] using finiteModelConstant_annihilator (Y)) i (by omega)
    have : Subsingleton (Hred a (i : ℤ)) :=
      (properConstantReductionCohomology (K := K) B X f a i).injective.subsingleton
    exact ModuleCat.isZero_of_subsingleton _
  apply isPerfect_compactSupportFrobeniusCohomology_single_of_reduction f (j) K 2 (a+1) (F_ a)
    (constantTowerLevel_powExact B X a) (2*(d : ℤ))
  · intro i hi
    lift i to ℕ using (by omega)
    exact high i (by omega)
  · intro i
    change Module.Finite (ZMod 2) (Hred a i)
    by_cases neg : i < 0
    · let Γ := etaleModuleGlobalSections.{0,0} (ZMod 2) (Y)
      have zero : IsZero ((Γ.rightDerivedPlus i).obj (G_ a)) := Functor.isZero_rightDerivedPlus_of_neg Γ _ i neg
      have z : IsZero (Hred a i) := zero.of_iso ((DerivedCategory.homologyFunctor _ i).mapIso
        (derivedDirectImageSectionsIsoDerivedGlobalSections (ZMod 2) (π) (G_ a)))
      have := ModuleCat.subsingleton_of_isZero z
      exact Module.Finite.of_finite
    lift i to ℕ using (le_of_not_gt neg)
    by_cases hi : i ≤ 2*d
    · have := fin i hi
      have : Finite (Hred a (i : ℤ)) := Finite.of_injective _
        (properConstantReductionCohomology (K := K) B X f a i).injective
      exact Module.Finite.of_finite
    · have := ModuleCat.subsingleton_of_isZero (high i (lt_of_not_ge hi))
      exact Module.Finite.of_finite

end DimensionGrowth.Marmon
