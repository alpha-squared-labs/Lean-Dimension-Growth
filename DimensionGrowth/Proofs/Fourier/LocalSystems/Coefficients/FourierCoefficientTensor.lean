/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierKernelReduction
import StacksFrontier.Homology.KFlat.ScalarBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ChangeOfRings

/-! Reduction of the integral Fourier kernel and its tensor product with a sheaf.
The projection formula uses the module universe of the small étale site. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.ArtinSchreier
  Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 300000

section Scalars
variable {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (X : Scheme.{0})
local notation "res" => etaleModuleRestrictScalars ρ X
local notation "extS" => etaleModuleExtendScalars ρ X
local instance coefficientTensorSheafify (A : Type) [CommRing A] : HasSheafify X.smallEtaleTopology (ModuleCat.{1} A) :=
  hasSheafifyEtale X A

/-- An integer vanishing in the coefficient ring annihilates each module sheaf. -/
theorem coefficientMultiple_zero (d : ℕ) (van : (d : S) = 0) (N : EtaleModules.{0,0} S X) :
    d • 𝟙 N = 0 := by
  apply (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{1} S)).map_injective
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero]
  ext U x
  simp [← Nat.cast_smul_eq_nsmul S, van]

/-- If L modulo d is the restriction of N, its ordinary extension of scalars
to the quotient ring is N. This uses right exactness of extension. -/
def extendScalarsOfCokernel (d : ℕ) (onto : Function.Surjective ρ) (van : (d : S) = 0)
    (L : EtaleModules.{0,0} R X) (N : EtaleModules.{0,0} S X)
    (e : cokernel (d • 𝟙 L) ≅ (res).obj N) : (extS).obj L ≅ N := by
  have := moduleCat_restrictScalars_full_of_surjective.{0} ρ onto
  let E := etaleModuleExtendScalars ρ X
  have : E.IsLeftAdjoint := (etaleModuleExtendScalarsAdj ρ X).isLeftAdjoint
  have := Functor.preservesZeroMorphisms_of_isLeftAdjoint E
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts E
  have : E.Additive := Functor.additive_of_preservesBinaryBiproducts E
  have eq : E.map (d • 𝟙 L) = 0 := by
    rw [Functor.map_nsmul,E.map_id,coefficientMultiple_zero X d van]
  exact cokernelZeroIsoTarget.symm ≪≫ cokernelIsoOfEq eq.symm ≪≫
    (PreservesCokernel.iso E _).symm ≪≫ E.mapIso e ≪≫
    asIso ((etaleModuleExtendScalarsAdj ρ X).counit.app N)

open CochainComplex.KFlat.ScalarBaseChange renaming projectionFormulaIso → moduleProjection,
  projectionFormulaIso_natural_right → projectionRight, projectionFormulaIso_natural_left → projectionLeft in
private def moduleScalarProjection :
    (𝟭 (ModuleCat.{1} S)).prod (ModuleCat.extendScalars.{0, 0, 1} ρ) ⋙ tensor _ ⋙
        ModuleCat.restrictScalars.{1} ρ ≅
      (ModuleCat.restrictScalars.{1} ρ).prod (𝟭 _) ⋙ tensor _ :=
  NatIso.ofComponents (fun X => moduleProjection ρ X.1 X.2) (fun {X Y} g => by
    obtain ⟨α, β⟩ := g
    change (ModuleCat.restrictScalars ρ).map (α ⊗ₘ (ModuleCat.extendScalars ρ).map β) ≫ _ =
      _ ≫ ((ModuleCat.restrictScalars ρ).map α ⊗ₘ β)
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, Functor.map_comp, Category.assoc,
      projectionRight, ← Category.assoc, projectionLeft,
      Category.assoc])

/-- The projection formula for presheaves of modules, computed objectwise. -/
private def presheafScalarProjection :
    (𝟭 (X.Etaleᵒᵖ ⥤ ModuleCat.{1} S)).prod
          ((Functor.whiskeringRight X.Etaleᵒᵖ _ _).obj (ModuleCat.extendScalars.{0, 0, 1} ρ)) ⋙
        tensor _ ⋙ (Functor.whiskeringRight X.Etaleᵒᵖ _ _).obj (ModuleCat.restrictScalars.{1} ρ) ≅
      ((Functor.whiskeringRight X.Etaleᵒᵖ _ _).obj (ModuleCat.restrictScalars.{1} ρ)).prod (𝟭 _) ⋙
        tensor _ :=
  NatIso.ofComponents (fun X => NatIso.ofComponents
    (fun U => (moduleScalarProjection ρ).app (X.1.obj U, X.2.obj U))
    (fun {U U'} g => (moduleScalarProjection ρ).hom.naturality
      ((X.1.map g, X.2.map g) : (X.1.obj U, X.2.obj U) ⟶ (X.1.obj U', X.2.obj U'))))
    (fun {X Y} g => by
      ext U : 2
      exact (moduleScalarProjection ρ).hom.naturality
        ((g.1.app U, g.2.app U) : (X.1.obj U, X.2.obj U) ⟶ (Y.1.obj U, Y.2.obj U)))

/-- Projection formula for the small étale site, natural in the sheaf over S
and in the sheaf over R. The module projection uses the larger universe
of sections. Sheafification follows Stacks.ModuleSheaf.restrictScalarsTensorExtendScalarsIso. -/
def etaleScalarProjection :
    (𝟭 (Sheaf X.smallEtaleTopology (ModuleCat.{1} S))).prod (etaleModuleExtendScalars ρ X) ⋙ tensor _ ⋙
        etaleModuleRestrictScalars ρ X ≅
      (etaleModuleRestrictScalars ρ X).prod (𝟭 _) ⋙ tensor _ :=
  let LS := presheafToSheaf X.smallEtaleTopology (ModuleCat.{1} S)
  let LR := presheafToSheaf X.smallEtaleTopology (ModuleCat.{1} R)
  let E' := (Functor.whiskeringRight X.Etaleᵒᵖ _ _).obj (ModuleCat.extendScalars.{0, 0, 1} ρ)
  let R' := (Functor.whiskeringRight X.Etaleᵒᵖ _ _).obj (ModuleCat.restrictScalars.{1} ρ)
  let H := (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{1} S)).prod (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{1} R))
  let e₁ : (𝟭 (Sheaf X.smallEtaleTopology (ModuleCat.{1} S))).prod (etaleModuleExtendScalars ρ X) ⋙ tensor _ ⋙
        etaleModuleRestrictScalars ρ X ≅
      H ⋙ (𝟭 _).prod E' ⋙ LS.prod LS ⋙ tensor _ ⋙ etaleModuleRestrictScalars ρ X :=
    Functor.isoWhiskerRight (NatIso.prod
      (asIso (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{1} S)).counit).symm (Iso.refl _)) _
  let e₂ : LS.prod LS ⋙ tensor _ ⋙ etaleModuleRestrictScalars ρ X ≅ tensor _ ⋙ R' ⋙ LR :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.Monoidal.μNatIso LS) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (tensor _)
        (sheafComposeNatIso X.smallEtaleTopology (ModuleCat.restrictScalars.{1} ρ)
          (sheafificationAdjunction X.smallEtaleTopology _) (sheafificationAdjunction X.smallEtaleTopology _)).symm
  let e₃ : (𝟭 _).prod E' ⋙ tensor _ ⋙ R' ⋙ LR ≅ R'.prod (𝟭 _) ⋙ LR.prod LR ⋙ tensor _ :=
    (Functor.associator _ _ _).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.associator _ _ _ ≪≫ presheafScalarProjection ρ X) LR ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Functor.Monoidal.μNatIso LR).symm
  let e₄ : H ⋙ R'.prod (𝟭 _) ⋙ LR.prod LR ⋙ tensor _ ≅
      (etaleModuleRestrictScalars ρ X).prod (𝟭 _) ⋙ tensor _ :=
    let c := asIso (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{1} R)).counit
    let b : (H ⋙ R'.prod (𝟭 _)) ⋙ LR.prod LR ≅ (etaleModuleRestrictScalars ρ X).prod (𝟭 _) :=
      (Iso.refl _ : (H ⋙ R'.prod (𝟭 _)) ⋙ LR.prod LR ≅
          (etaleModuleRestrictScalars ρ X ⋙ sheafToPresheaf X.smallEtaleTopology _ ⋙ LR).prod
            (sheafToPresheaf X.smallEtaleTopology _ ⋙ LR)) ≪≫
        NatIso.prod (Functor.isoWhiskerLeft (etaleModuleRestrictScalars ρ X) c ≪≫
          Functor.rightUnitor _) c
    (Functor.associator _ _ _).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight b _
  e₁ ≪≫ Functor.isoWhiskerLeft H (Functor.isoWhiskerLeft _ e₂ ≪≫ e₃) ≪≫ e₄

end Scalars
open EllipticArtinSchreier BettiPhaseGraph
variable (B : BigEtaleSite.{0}) {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Rₙ" n:arg => characterOrderLevel ι ψ (n+1)

/-- Extension of scalars identifies the actual vector pairing kernels at
any two positive precisions of the original character order. -/
def originalOrderVectorKernelExtend (m : ℕ) {r t : ℕ} (le : r ≤ t)
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X)) :
    (etaleModuleExtendScalars (originalOrderReduce ι ψ le) _).obj
      (fourierVectorKernel k m (Rₙ t) (originalOrderCharacter ι ψ t) B o) ≅
      fourierVectorKernel k m (Rₙ r) (originalOrderCharacter ι ψ r) B o := by
  have van : ((2^(r+1):ℕ) : Rₙ r) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _) _, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.span_singleton_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact extendScalarsOfCokernel _ _ _ (Ideal.Quotient.factor_surjective _) van _ _
    (originalOrderVectorKernelReduction B ι ψ m le o)
end DimensionGrowth.Fourier
