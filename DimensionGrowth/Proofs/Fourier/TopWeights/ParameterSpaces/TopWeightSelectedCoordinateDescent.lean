/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedGenericOneRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericCoordinateExcision
import Mathlib.Order.SuccPred.ENat

/-! Localization of the actual selected tower along a smooth affine-line
coordinate. The middle open is chosen after the coordinate; arbitrary
further shrinkage there is allowed in the dimension induction. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius Topology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier KummerSign DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace qsNoetherian
attribute [local irreducible] characterOrder characterCoefficientField

variable {k A K : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] [Field K] [Fintype K]
    (r u : A) (et : Algebra.Etale A (Cover u)) (C : OpenClosedCut (Spec (.of A))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {X S : Scheme.{0}} [IsNoetherian X] [IsIntegral X] [IsIntegral S] [IsNormal S] [IsAffine S]
    (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (s : X ⟶ Spec (.of A)) (g : X ⟶ S) [IsSeparated g] [LocallyOfFiniteType g]
    (J : CompactificationOf (Over.mk g))
local notation "O" => ↥(characterOrder ι ψ)
local notation "D" => selectedOrderDiagram r u C ι ψ et
local notation "pull" z:arg => etaleModuleInverseImage.{0,0} (O) (z)
local notation "line" => 𝔸(ULift (Fin 1); S)

omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsIntegral X] [IsAffine S] [IsSeparated g] [LocallyOfFiniteType g] in
private theorem pointedRows_of_pulledRows {Y : Scheme.{0}} (j : Y ⟶ X)
    (L : CompactificationOf (Over.mk (j ≫ g))) (good : denseCompactOrderRows ι ψ f (j ≫ g) L ((D) ⋙ pull (j ≫ s))) :
    ∃ (W : S.Opens) (ir : IrreducibleSpace W.toScheme), letI := ir
      ∃ y : GeometricPoint W.toScheme, ∀ i : ℤ,
        finiteRealizableOnOpen ι ψ f (restrictedCompactRow j g L ((D) ⋙ pull s) i) W y := by
  obtain ⟨W,_,⟨x,mem⟩,rows⟩ := good
  have : Nonempty W.toScheme := ⟨⟨x,mem⟩⟩
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  let y := geometricPointAt W.toScheme ⟨x,mem⟩
  refine ⟨W,inferInstance,y,fun i ↦ ?_⟩
  let e := Functor.isoWhiskerLeft (D) (etaleModuleInverseImageCompIso (O) j s) ≪≫ (Functor.associator _ _ _).symm
  let iso := Functor.isoWhiskerRight (Functor.isoWhiskerRight e (lowerShriekHomology (O) (j ≫ g) L i)) (pull W.ι)
  exact finiteRealizable_of_iso ι ψ isGeometricallyUnibranch_of_isNormal y (W.ι ≫ f) iso (rows y i).1 (rows y i).2

/-- A smooth integral source of relative dimension d+1 reduces to its
actual coordinate chart of relative dimension d over the affine line
and closed sources of generic dimension at most d. The compactification
of the total source and all transition maps of the selector are retained. -/
theorem selectedOrderRows_smoothCoordinateInduction (d : ℕ) [SmoothOfRelativeDimension (d+1) g]
    (lower : ∀ {Z : Scheme.{0}} (z : Z ⟶ X) [IsClosedImmersion z] [IsNoetherian Z],
      topologicalKrullDim ((z ≫ g).fiber (genericPoint S)) ≤ (d : WithBot ℕ∞) →
      denseCompactOrderRows ι ψ f (z ≫ g) (J.restrictClosed z) ((D) ⋙ pull (z ≫ s))) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : (U : Set X).Nonempty) (p : U.toScheme ⟶ (line)),
      SmoothOfRelativeDimension d p ∧ IsAffineHom p ∧ IsDominant p ∧ p ≫ (line) ↘ S = U.ι ≫ g ∧
      ∀ V : (line).Opens, IsAffineOpen V → (V : Set (line)).Nonempty →
        let j := (p ⁻¹ᵁ V).ι ≫ U.ι
        denseCompactOrderRows ι ψ f (j ≫ g) (J.restrictOpen j) ((D) ⋙ pull (j ≫ s)) →
          denseCompactOrderRows ι ψ f g J ((D) ⋙ pull s) := by
  obtain ⟨U,aff,live,p,sm,pa,dom,fac,chart⟩ := exists_smoothCoordinate_with_closedBoundary d g
  refine ⟨U,aff,live,p,sm,pa,dom,fac,?_⟩
  intro V va vn j good
  obtain ⟨_,_,_,_,_,_,_,_,Z,z,closed,cover,dim⟩ := chart V va vn
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian S := ⟨⟩
  have : IsLocallyNoetherian X := @IsNoetherian.toIsLocallyNoetherian X inferInstance
  have : LocallyOfFiniteType z := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType z).mp inferInstance).2
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian z
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace z
  have : IsNoetherian Z := ⟨⟩
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion ((p ⁻¹ᵁ V).ι ≫ U.ι))
  have : IsLocallyNoetherian (p ⁻¹ᵁ V).toScheme := isLocallyNoetherian_of_isOpenImmersion j
  have : TopologicalSpace.NoetherianSpace (p ⁻¹ᵁ V).toScheme := j.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian (p ⁻¹ᵁ V).toScheme := ⟨⟩
  have low := lower z (ENat.WithBot.lt_add_one_iff.mp (by simpa only [Nat.cast_add,Nat.cast_one] using dim))
  have tors (t : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 (((D) ⋙ pull s).obj t)=0 :=
    ⟨2^(t.unop+1), by positivity, EtaleCompactSections.coefficientAnnihilator_map (pull s) (selectedOrderDiagram_exponent r u C ι ψ et t)⟩
  exact characterExcision_denseCompactRows ι ψ j z cover g f J (J.restrictOpen j) (J.restrictClosed z)
    ((D) ⋙ pull s) tors (pointedRows_of_pulledRows r u et C ι ψ f s g j _ good) (pointedRows_of_pulledRows r u et C ι ψ f s g z _ low)

/-- For a relative surface, the lower-dimensional boundary is discharged
by the original generic-curve theorem. Only the restricted pair of
relative curves needs companions, on any chosen affine middle open. -/
theorem selectedOrderRows_surfaceCoordinateCurve [SmoothOfRelativeDimension 2 g]
    (unit : IsUnit u) (two : IsUnit (2:A)) (odd : ringChar k ≠ 2) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : (U : Set X).Nonempty) (p : U.toScheme ⟶ (line)),
      SmoothOfRelativeDimension 1 p ∧ IsAffineHom p ∧ IsDominant p ∧ p ≫ (line) ↘ S = U.ι ≫ g ∧
      ∀ V : (line).Opens, IsAffineOpen V → (V : Set (line)).Nonempty →
        let j := (p ⁻¹ᵁ V).ι ≫ U.ι
        denseCompactOrderRows ι ψ f (j ≫ g) (J.restrictOpen j) ((D) ⋙ pull (j ≫ s)) →
          denseCompactOrderRows ι ψ f g J ((D) ⋙ pull s) := by
  let B := BigEtaleSite.ofSet ({S} : Set Scheme.{0})
  let P := B.obj S (BigEtaleSite.contains_ofSet _ (Set.mem_singleton _))
  have : IsIntegral P.obj := ‹IsIntegral S›
  have : IsNormal P.obj := ‹IsNormal S›
  have : IsAffine P.obj := ‹IsAffine S›
  apply selectedOrderRows_smoothCoordinateInduction r u et C ι ψ f s g J 1
  intro Z z _ _ bound
  have : LocallyOfFiniteType z := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType z).mp inferInstance).2
  exact selectedGenericOne_compactOrderRows (S:=P) r u unit two et C ι ψ odd B f (z ≫ s)
    (z ≫ g) (J.restrictClosed z) (by simpa only [Nat.cast_one] using bound)

end DimensionGrowth.Deligne
