/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizedLine
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.PunctualEtaleModule
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.ShrinkCoefficients
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformFirstCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierNoPunctualSectionsDegreeZeroProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositeDegreeVanishing

/-! Absence of punctual subsheaves and constructibility of the normalized Fourier transform in the two degrees of a perverse complex on a curve. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated AlgebraicGeometry
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard fourierTransformCommShift isTriangulated_fourierTransform
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable (k Λ : Type) [Field k] [Fintype k] [CommRing Λ] [Finite Λ]
    (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (affineLineStructureMap k)))
local notation "A₀" => EtaleModules.{0,0} Λ (Spec (.of (Polynomial k)))
local notation "D₀" => DerivedCategory.Plus (A₀)
local notation "Φ" => fourierTransform k Λ ψ B o j
local notation "N" => normalizedLineTransform k Λ ψ B o j
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i

/-- The negative-degree sheaf of a perverse complex on a curve has no
nonzero subsheaf supported on a finite set of points. -/
@[expose] def noPunctualSubsheaf (M : A₀) : Prop :=
  ∀ (P : A₀) (f : P ⟶ M) [Mono f], IsPunctualEtaleModule Λ P → IsZero P

/-- A constructible sheaf without punctual subsheaves has vanishing ordinary degree zero after the unnormalized integral. -/
theorem lineFourierZero_of_noPunctual (M : A₀) (hc : IsConstructibleEtaleModule Λ M)
    (free : noPunctualSubsheaf k Λ M) :
    IsZero ((H 0).obj ((Φ).obj ((DerivedCategory.Plus.singleFunctor (A₀) 0).obj M))) := by
  obtain ⟨V,ne,loc,_⟩ := exists_opens_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule Λ hc hc
  have : Nonempty V.toScheme := ne.to_subtype
  apply fourierNoPunctualSectionsDegreeZeroInput k Λ ψ B o j M V.ι loc
  let I := etaleModuleInverseImage.{0,0} Λ V.ι
  let adj := etaleModuleInverseImageAdj.{0,0} Λ V.ι
  have hm : Mono (I.map (adj.unit.app M)) := @IsSplitMono.mono _ _ _ _ _
    (IsSplitMono.mk' ⟨adj.counit.app (I.obj M), adj.left_triangle_components M⟩)
  have : PreservesFiniteLimits I := etaleModuleInverseImage_preservesFiniteLimits Λ V.ι
  have hk := (@isZero_kernel_of_mono _ _ _ _ _ _ hm _).of_iso (PreservesKernel.iso I (adj.unit.app M))
  exact Abelian.mono_of_kernel_ι_eq_zero _ ((free _ (kernel.ι (adj.unit.app M))
    ⟨V.toScheme,V.ι,inferInstance,inferInstance,hk⟩).eq_of_src _ _)

/-- Finite-coefficient constructible sheaves on a Noetherian scheme form a Serre class. -/
theorem constructibleSerre (T : Scheme.{0}) [IsNoetherian T] :
    (IsConstructibleEtaleModule (X := T) Λ).IsSerreClass := by
  let C := BigEtaleSite.containing T
  let mem := BigEtaleSite.contains_containing T
  let V := C.obj T mem
  have : IsNoetherian V.obj := inferInstanceAs (IsNoetherian T)
  have : IsNoetherianRing Λ := inferInstance
  let P : ObjectProperty (Sheaf (SmallEtale.topology C V.obj V.property) (ModuleCat.{1} Λ)) :=
    fun M ↦ IsConstructibleModuleSheaf C V Λ M
  have : HasSheafify (SmallEtale.topology C V.obj V.property) (ModuleCat.{1} Λ) := SmallEtale.hasSheafify_moduleCat.{0,0,0} C V Λ
  have : P.IsSerreClass := isSerreClass_isConstructibleModuleSheaf_of_small.{0,0} C Λ V
  have eq : IsConstructibleEtaleModule (X := T) Λ = P.inverseImage (etaleModuleToBoundedSite Λ C mem) := by
    funext M
    exact propext (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ C mem M)
  rw [eq]
  infer_instance

omit [Fintype k] in
/-- Constructible finite-coefficient sheaves on the affine line form a Serre class. -/
theorem lineConstructibleSerre :
    (IsConstructibleEtaleModule (X := Spec (.of (Polynomial k))) Λ).IsSerreClass :=
  constructibleSerre Λ _

set_option maxHeartbeats 800000 in
/-- The cohomology of the normalized transform of a complex in degrees
minus one and zero is constructible in every degree. -/
theorem normalizedLine_twoDegreeConstructible (X : D₀) [X.IsGE (-1)] [X.IsLE ((-1 : ℤ)+1)]
    (hc : ∀ q, IsConstructibleEtaleModule Λ ((H q).obj X)) (i : ℤ) :
    IsConstructibleEtaleModule Λ ((H i).obj ((N).obj X)) := by
  let P := IsConstructibleEtaleModule (X := Spec (.of (Polynomial k))) Λ
  have : P.IsSerreClass := lineConstructibleSerre k Λ
  obtain ⟨M,Q,f,g,h,dist,⟨eM⟩,⟨eQ⟩⟩ := Stacks.DerivedCategoryPlus.exists_distTriang_singleFunctor_of_isGE_of_isLE X (-1)
  have mapped := (Φ).map_distinguished _ dist
  have ex := (H 0).homologySequence_exact₂ _ mapped (1+i)
  have single (A : A₀) (q : ℤ) (cA : P A) :
      P ((H (1+i)).obj ((Φ).obj ((DerivedCategory.Plus.singleFunctor (A₀) q).obj A))) := by
    obtain ⟨e⟩ := Stacks.DerivedCategoryPlus.nonempty_homology_map_singleFunctor_iso (Φ) q (1+i) (1+i-q) (by omega) A
    exact P.prop_of_iso e.symm (isConstructibleEtaleModule_homology_fourierTransform k Λ ψ B o j A cA _)
  exact P.prop_of_iso (((H 0).shiftIso 1 i (1+i) rfl).app _).symm (P.prop_X₂_of_exact ex
    (single M _ (P.prop_of_iso eM.symm (hc _))) (single Q _ (P.prop_of_iso eQ.symm (hc _))))

end DimensionGrowth.Fourier
