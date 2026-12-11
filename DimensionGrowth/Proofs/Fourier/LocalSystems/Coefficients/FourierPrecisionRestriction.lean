/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierFiniteSupportHeart
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierTransformTower
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.RestrictionOfScalars
import StacksFrontier.Homology.DerivedCategory.MapHomologyIso

/-! On the original finite coefficient rings, restriction of scalars lifts
to the bounded constructible categories, together with its Fourier comparison. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R S : Type} [CommRing R] [CommRing S] [Finite R] [Finite S]
    (ρ : R →+* S) (onto : Function.Surjective ρ)

include onto in
/-- Restriction along a quotient of finite rings preserves constructible étale sheaves. -/
theorem restrict_constructible (X : Scheme.{0}) (M : EtaleModules.{0,0} S X)
    (co : IsConstructibleEtaleModule S M) :
    IsConstructibleEtaleModule R ((etaleModuleRestrictScalars ρ X).obj M) := by
  let B := BigEtaleSite.ofSet ({X} : Set Scheme.{0})
  have hx : B.Contains X := BigEtaleSite.contains_ofSet _ (by simp)
  exact (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf R B hx _).mpr
    (isConstructibleModuleSheaf_restrictScalars B (B.obj X hx) R S ρ onto _
      ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf S B hx _).mp co))

variable (k : Type) [Field k] (m : ℕ)
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "P" T:arg => vectorBoundedConstructible k m T

/-- Restriction along a finite quotient preserves bounded constructible complexes. -/
@[expose] def boundedConstructibleRestrict :
    (P S).FullSubcategory ⥤ (P R).FullSubcategory := by
  let T := etaleModuleRestrictScalars ρ (V)
  apply (P R).lift ((P S).ι ⋙ T.mapDerivedCategoryPlus)
  intro X
  obtain ⟨⟨⟨a,l⟩,⟨b,h⟩⟩,co⟩ := X.property
  let e (i : ℤ) := (StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso T i).app X.obj.obj
  exact ⟨⟨⟨a,fun i hi ↦ (T.map_isZero (l i hi)).of_iso (e i)⟩,
    ⟨b,fun i hi ↦ (T.map_isZero (h i hi)).of_iso (e i)⟩⟩,
    fun i ↦ (IsConstructibleEtaleModule R).prop_of_iso (e i).symm (restrict_constructible ρ onto (V) _ (co i))⟩

variable [Fintype k] (B : BigEtaleSite.{0}) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
local notation "A" a:arg => characterOrderLevel ι ψ (a+1)
local notation "F" a:arg => boundedConstructibleVectorTransform k m (A a) (originalOrderCharacter ι ψ a) B (fourierOriginLift k) j

/-- Scalar restriction between any two positive precisions as a functor
on the original bounded constructible categories. -/
@[expose] def originalOrderBoundedRestrict {r t : ℕ} (h : r ≤ t) :
    (P (A r)).FullSubcategory ⥤ (P (A t)).FullSubcategory :=
  boundedConstructibleRestrict (originalOrderReduce ι ψ h)
    (Ideal.Quotient.factor_surjective _) k m

/-- The Fourier equivalences and scalar restriction commute on bounded
constructible complexes, including their morphisms. -/
def originalOrderBoundedFourierRestrict {r t : ℕ} (h : r ≤ t) :
    let G := originalOrderBoundedRestrict k m ι ψ h
    G ⋙ (F t) ≅ (F r) ⋙ G := by
  apply ((P (A t)).fullyFaithfulι.whiskeringRight _).preimageIso
  exact Functor.isoWhiskerLeft (P (A r)).ι
    (originalOrderVectorTransformRestrict B ι ψ m h (fourierOriginLift k) j)

end DimensionGrowth.Fourier
