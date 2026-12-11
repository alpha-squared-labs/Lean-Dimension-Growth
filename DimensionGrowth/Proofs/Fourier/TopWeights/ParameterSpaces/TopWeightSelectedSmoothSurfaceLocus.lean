/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightSmoothSurfaceRows
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericPureSmoothTests
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericNormalCompactification

/-! Excision of the singular boundary of an irreducible family of
generic relative dimension at most two. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Topology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier KummerSign DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace qsNoetherian
attribute [local irreducible] characterOrder characterCoefficientField

variable {k K A : Type} [Field k] [Fintype k] [Field K] [Fintype K] [CommRing A] [Nontrivial A] [Algebra k A]
    (r u : A) (unit : IsUnit u) (two : IsUnit (2:A)) (et : Algebra.Etale A (Cover u))
    (C : OpenClosedCut (Spec (.of A))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
    {X S : Scheme.{0}} [IsNoetherian X] [IrreducibleSpace X] [IsIntegral S] [IsNormal S] [IsAffine S]
    (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f] (s : X ⟶ Spec (.of A))
    (g : X ⟶ S) [IsSeparated g] [LocallyOfFiniteType g] (J : CompactificationOf (Over.mk g))
local notation "O" => ↥(characterOrder ι ψ)
local notation "D" => selectedOrderDiagram r u C ι ψ et
local notation "pull" z:arg => etaleModuleInverseImage.{0,0} (O) (z)

include unit two odd in
/-- An irreducible source admitting a nonempty smooth open passes the
successor dimension step after compact excision of its closed boundary. -/
theorem selectedOrderRows_smoothOpenSucc (n : ℕ) (lower : SelectedRowsInDimension r u et C ι ψ K n)
    (dim : topologicalKrullDim (g.fiber (genericPoint S)) ≤ ((n+1 : ℕ) : WithBot ℕ∞))
    (U : X.Opens) (live : (U : Set X).Nonempty) [Smooth (U.ι ≫ g)] :
    denseCompactOrderRows ι ψ f g J ((D) ⋙ pull s) := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian S := ⟨⟩
  have : IsLocallyNoetherian X := @IsNoetherian.toIsLocallyNoetherian X inferInstance
  have : QuasiCompact g := quasiCompact_of_compactSpace _
  have : Nonempty U.toScheme := live.to_subtype
  have : IrreducibleSpace U.toScheme := U.ι.isOpenEmbedding.irreducibleSpace
  have : IsDominant U.ι := ⟨by change Dense (Set.range U.ι.base); rw [U.range_ι]; exact U.isOpen.dense live⟩
  have same := Fourier.genericFiber_dimension_denseOpen (S:=S) U.ι g
  obtain ⟨d,le,sm⟩ := Fourier.exists_pureSmoothDimension_le_of_genericFiber (S:=S) (U.ι ≫ g) (n:=n+1)
    (same.symm.le.trans dim)
  by_cases heq : d=n+1
  · subst d
    have : IsNormal U.toScheme := isNormal_of_smooth (U.ι ≫ g)
    have reducedStalk {R : Type} [CommRing R] [IsDomain R] : _root_.IsReduced R := inferInstance
    have : IsReduced U.toScheme := @isReduced_of_isReduced_stalk _ (fun x ↦ @reducedStalk _ _ (IsNormal.stalk_isDomain (X:=U.toScheme) x))
    have : IsIntegral U.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
    have : TopologicalSpace.NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
    have : IsNoetherian U.toScheme := ⟨⟩
    apply selectedOrderRows_of_denseOpenDimensionStep r u et C ι ψ f s g J n U.ι (J.restrictOpen U.ι)
      (by rw [U.range_ι]; exact U.isOpen.dense live) dim _
      (selectedOrderRows_smoothSucc r u unit two et C ι ψ odd f (U.ι ≫ s) (U.ι ≫ g) _ n lower)
    intro Z z _ _ low
    have : LocallyOfFiniteType z := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType z).mp inferInstance).2
    exact lower f (z ≫ s) (z ≫ g) _ low
  · have le' : d ≤ n := by omega
    have low := topologicalKrullDim_fiber_le_of_smoothOfRelativeDimension d (U.ι ≫ g) (genericPoint S)
    exact lower f s g J ((same.le.trans low).trans (by exact_mod_cast le'))

include unit two odd in
/-- An irreducible source of generic dimension at most two with a
nonempty smooth open has finite realizable compact rows over one affine open. -/
theorem selectedOrderRows_genericTwoSmoothOpen
    (dim : topologicalKrullDim (g.fiber (genericPoint S)) ≤ 2)
    (U : X.Opens) (live : (U : Set X).Nonempty) [Smooth (U.ι ≫ g)] :
    denseCompactOrderRows ι ψ f g J ((D) ⋙ pull s) := by
  apply selectedOrderRows_smoothOpenSucc r u unit two et C ι ψ odd f s g J 1 _ (by simpa using dim) U live
  exact selectedRowsInDimension_one r u unit two et C ι ψ odd

end DimensionGrowth.Deligne
