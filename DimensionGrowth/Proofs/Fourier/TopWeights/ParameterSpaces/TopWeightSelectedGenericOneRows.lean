/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightDecidedNormalSourceOpen
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedNormalSourceRows
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericAffineTests

/-! Generic relative dimension at most one for the original constructible
Artin–Schreier–Kummer order tower, with arbitrary cuts and source. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Topology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier KummerSign DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace qsNoetherian
attribute [local irreducible] characterOrder characterCoefficientField

variable {k A K : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] [Field K] [Fintype K]
    (r u : A) (unit : IsUnit u) (two : IsUnit (2:A)) (et : Algebra.Etale A (Cover u))
    (C : OpenClosedCut (Spec (.of A))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
    (B : BigEtaleSite.{0}) {S : B.Scheme} [IsIntegral S.obj] [IsNormal S.obj] [IsAffine S.obj]
    (f : S.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f]
local notation "O" => ↥(characterOrder ι ψ)
local notation "pull" z:arg => etaleModuleInverseImage.{0,0} (O) (z)
local notation "D" => selectedOrderDiagram r u C ι ψ et

include unit two odd in
/-- On an arbitrary Noetherian source with generic fibres of dimension at
most one, every compact degree of the original selected tower is finite
lisse and has a real companion at all marks on one nonempty affine open. -/
private theorem selectedOrderRows_of_retainedImmersions {X : Scheme.{0}} [IsNoetherian X]
    (s : X ⟶ Spec (.of A)) (g : X ⟶ S.obj) [LocallyOfFiniteType g] [IsSeparated g]
    (J : CompactificationOf (Over.mk g))
    (bound : ∀ {Y : Scheme.{0}} (a : Y ⟶ X) [IsImmersion a] (b : Y ⟶ S.obj),
      b = a ≫ g → (∀ y : Y, (a ≫ s) y ∈ C.support) → topologicalKrullDim (b.fiber (genericPoint S.obj)) ≤ 1) :
    denseCompactOrderRows ι ψ f g J ((D) ⋙ pull s) := by
  have : IsLocallyNoetherian S.obj := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian S.obj := ⟨⟩
  have tors (t : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 (((D) ⋙ pull s).obj t)=0 := by
    exact ⟨2^(t.unop+1), by positivity, EtaleCompactSections.coefficientAnnihilator_map (pull s)
      (selectedOrderDiagram_exponent r u C ι ψ et t)⟩
  apply denseCompactOrderRows_of_sourceCharts ι ψ f g J _ tors
  intro Y a _ ny ne
  have : LocallyOfFiniteType a := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType a).mp inferInstance).2
  obtain ⟨U,live,T,j,cj,sj,aff,integ,norm,test⟩ := exists_decidedNormalAffineSourceOpen (a ≫ g ≫ f) (a ≫ s) C.opens
  refine ⟨U,live,?_⟩
  intro b eq _ _ L E e exp
  have : IsLocallyNoetherian Y := @IsNoetherian.toIsLocallyNoetherian Y ny
  have : TopologicalSpace.NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian U.toScheme := ⟨⟩
  let v := U.ι ≫ a
  let iso : E ≅ (D) ⋙ pull (v ≫ s) := e ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (D) (etaleModuleInverseImageCompIso (O) v s).symm
  apply selectedOrderRows_of_decidedNormalSourceOnSupport r u unit two et C ι ψ odd B f j (v ≫ s) _ b L E iso exp (bound v b eq)
  simpa only [v,Category.assoc] using test

include unit two odd in
/-- On an arbitrary Noetherian source with generic fibres of dimension at
most one, every compact degree of the original selected tower is finite
lisse and has a real companion at all marks on one nonempty affine open. -/
theorem selectedGenericOne_compactOrderRows {X : Scheme.{0}} [IsNoetherian X]
    (s : X ⟶ Spec (.of A)) (g : X ⟶ S.obj) [LocallyOfFiniteType g] [IsSeparated g]
    (J : CompactificationOf (Over.mk g))
    (bound : topologicalKrullDim (g.fiber (genericPoint S.obj)) ≤ 1) :
    denseCompactOrderRows ι ψ f g J ((D) ⋙ pull s) := by
  apply selectedOrderRows_of_retainedImmersions r u unit two et C ι ψ odd B f s g J
  intro Y a _ b eq _
  exact (Fourier.dimension_over_open g b a (𝟙 S.obj) (by simpa using eq)).trans bound

include unit two odd in
/-- Only the selected part of the generic fibre is required to have
dimension at most one; discarded strata may have arbitrary dimension. -/
theorem selectedSupportGenericOne_compactOrderRows {X : Scheme.{0}} [IsNoetherian X]
    (s : X ⟶ Spec (.of A)) (g : X ⟶ S.obj) [LocallyOfFiniteType g] [IsSeparated g]
    (J : CompactificationOf (Over.mk g))
    (bound : topologicalKrullDim ↥((g ⁻¹' {genericPoint S.obj}) ∩ (s ⁻¹' C.support) : Set X) ≤ 1) :
    denseCompactOrderRows ι ψ f g J ((D) ⋙ pull s) := by
  apply selectedOrderRows_of_retainedImmersions r u unit two et C ι ψ odd B f s g J
  intro Y a _ b eq retained
  let F := g ⁻¹' {genericPoint S.obj} ∩ s ⁻¹' C.support
  let v : (b ⁻¹' {genericPoint S.obj}) → F := fun y ↦ ⟨a y.1,⟨by
    change (a ≫ g) y.1 = genericPoint S.obj
    rw [←eq]; exact y.2,retained y.1⟩⟩
  rw [IsHomeomorph.topologicalKrullDim_eq _ (b.fiberHomeo _).isHomeomorph]
  exact (((a.isEmbedding.isInducing.comp IsInducing.subtypeVal).codRestrict (fun y ↦ (v y).2)).topologicalKrullDim_le).trans bound

end DimensionGrowth.Deligne
