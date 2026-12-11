/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionPrecisionComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.MatrixContinuousModule
import all DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierKernelReduction
import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientTensor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LisseEtaleSheafMonodromy
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierCoefficientVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseSheafRestrictScalarsNaturality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.MatrixContinuousModuleScalarSplitting

/-! The finite free lisse sheaves of a common coefficient lattice, and their
actual scalar reductions on the connected small étale site. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix Stacks.EtaleCohomology
  Stacks.GroupCohomology Stacks.ArtinSchreier
open scoped MatrixGroups
namespace DimensionGrowth.Fourier
attribute [local instance] padicIntAlgebraOfRat
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

variable {E : IntermediateField ℚ_[2] (PadicAlgCl 2)} [FiniteDimensional ℚ_[2] E] {r : ℕ}
local notation "A" n:arg => extensionIntegerLevel E n

/-- Reducing the integral matrices acts on a free module of the original rank. -/
abbrev extensionModelMonodromy {G : Type*} [Group G] [TopologicalSpace G]
    {σ : G →* GL (Fin r) (PadicAlgCl 2)} (M : CommonFieldIntegralModel σ E) (n : ℕ) :
    G →* GL (Fin r) (A n) :=
  (GeneralLinearGroup.map (Ideal.Quotient.mk _)).comp M.integerRepresentation

variable (B : BigEtaleSite.{0}) (X : B.Scheme) [ConnectedSpace X.obj] (x : GeometricPoint X.obj)
    {σ : EtaleFundamentalGroup X.obj x →* GL (Fin r) (PadicAlgCl 2)} (M : CommonFieldIntegralModel σ E)
local notation "P" n:arg => matrixContinuousModule.{1,1} (A n) (extensionModelMonodromy M n) (M.level_open n)

/-- The sheaf on the given stratum, with the monodromy of the chosen lattice. -/
abbrev extensionModelLisseSheaf (n : ℕ) : EtaleModules.{0,0} (A n) X.obj :=
  (lisseEtaleSheaf B X x (A n)).obj (P n)

theorem extensionModelLisseSheaf_lisse (n : ℕ) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (A n) X.obj.smallEtaleTopology
      (extensionModelLisseSheaf B X x M n) :=
  isFiniteTypeLocallyConstant_lisseEtaleSheaf B X x (P n)

local notation "L" n:arg => extensionModelLisseSheaf B X x M n

/-- Quotienting by the lower power of two computes the lower level on the
étale site, with its monodromy. -/
def extensionModelLisseCokernel {s t : ℕ} (st : s ≤ t) :
    cokernel ((2^(s+1):ℕ) • 𝟙 (L t)) ≅
      (etaleModuleRestrictScalars (extensionIntegerReduce E st) X.obj).obj (L s) := by
  let d := 2^(s+1)
  let φ := extensionIntegerReduce E st
  have ker (a : A t) : φ a = 0 ↔ ∃ b, (d : A t)*b = a :=
    quotient_factor_kernel _ _ _ _ (by rw [Ideal.span_singleton_pow,Nat.cast_pow,Nat.cast_ofNat]) a
  let N := finiteTypeContinuousModuleRestrictScalars φ (P s)
  let u : (P t).obj.obj.obj.V →ₗ[A t] N.obj.obj.obj.V :=
    { toFun := fun a ↦ ULift.up (φ ∘ a.down)
      map_add' := fun a b ↦ ULift.ext (funext fun i ↦ φ.map_add (a.down i) (b.down i))
      map_smul' := fun c a ↦ ULift.ext (funext fun i ↦ φ.map_mul c (a.down i)) }
  let q : (P t) ⟶ N := finiteTypeContinuousModuleLinearHom u fun g a ↦ by
    apply ULift.ext
    funext i
    exact RingHom.map_mulVec φ ((extensionModelMonodromy M t g).val) a.down i
  let h := finiteTypeContinuousModuleSMul (A t) (P t) (d:A t)
  have z : h ≫ q = 0 := by
    apply finiteTypeContinuousModule_hom_ext_apply
    intro a
    exact ULift.ext (funext fun i ↦ (ker _).mpr ⟨a.down i,rfl⟩)
  have surj : Function.Surjective q.hom.hom.hom.hom.hom := by
    intro a
    have onto : Function.Surjective φ := Ideal.Quotient.factor_surjective _
    choose b hb using fun i ↦ onto (a.down i)
    exact ⟨ULift.up b,ULift.ext (funext hb)⟩
  have ex (a : (P t).obj.obj.obj.V) (ha : q.hom.hom.hom.hom.hom a = 0) :
      ∃ b, h.hom.hom.hom.hom.hom b = a := by
    choose b hb using fun i ↦ (ker _).mp (congrArg (fun v ↦ v.down i) ha)
    exact ⟨ULift.up b,ULift.ext (funext hb)⟩
  let hc := isColimitLisseEtaleSheafCokernelCofork (B := B) (X := X) (x := x) h q z surj ex
  have mult : (lisseEtaleSheaf B X x (A t)).map h = d • 𝟙 (L t) := by
    rw [←etaleModuleSMul_app_lisseEtaleSheaf,etaleModuleSMul_app_eq_smul_id,Nat.cast_smul_eq_nsmul]
  letI : HasCokernel ((lisseEtaleSheaf B X x (A t)).map h) := ⟨⟨_,hc⟩⟩
  exact cokernelIsoOfEq mult.symm ≪≫ (cokernelIsCokernel _).coconePointUniqueUpToIso hc ≪≫
    (lisseEtaleSheafRestrictScalarsModuleIso B X x φ (P s)).symm

/-- Ordinary scalar extension of the lisse lattice computes every lower
precision, including when the coefficient field is ramified. -/
def extensionModelLisseReduction {s t : ℕ} (st : s ≤ t) :
    (etaleModuleExtendScalars (extensionIntegerReduce E st) X.obj).obj (L t) ≅ (L s) := by
  have z : ((2^(s+1):ℕ) : A s) = 0 := by
    rw [←map_natCast (Ideal.Quotient.mk _) _,Ideal.Quotient.eq_zero_iff_mem,
      Ideal.span_singleton_pow,Nat.cast_pow,Nat.cast_ofNat]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact extendScalarsOfCokernel _ _ _ (Ideal.Quotient.factor_surjective _) z _ _
    (extensionModelLisseCokernel B X x M st)

end DimensionGrowth.Fourier
