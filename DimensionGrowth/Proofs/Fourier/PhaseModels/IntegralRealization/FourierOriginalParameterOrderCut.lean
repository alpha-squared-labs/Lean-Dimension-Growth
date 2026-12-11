/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeCellOriginalOrder
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalParameterTower
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierAlgebraicSpecializationRanks

/-! Both characteristic ranges give the same compact cohomology tower
on the actual pushout of an original signed cell over its parameter open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {b p n : ℕ} (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val))
    {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
    (θ : IntegralPatternRing (p+n+2) b s →+* K) (Q : PrimeSpectrum (Poly K p)) (h : Poly K p)
local notation "A₀" => (Poly K p ⧸ Q.asIdeal)
local notation "S₀" => Localization.Away (Ideal.Quotient.mk Q.asIdeal h)
local notation "T₀" => originalParameterCellRing s a θ Q h
local notation "t₀" => originalParameterCellInclusion s a θ Q h
local notation "g₀" => originalParameterCellMap s a θ Q h
local notation "b₀" => (g₀).comp (Polynomial.C : S₀ →+* Polynomial (S₀))
local notation "c₀" => (algebraMap (A₀) (S₀)).comp (Ideal.Quotient.mk Q.asIdeal)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "X₀" => Spec (.of (S₀))
local notation "u" => integralSignedGraphWeightIndex p n
local notation "keep" => integralSignedGraphParameterIndex p n
local notation "old" => integralSignedCellProjection s a (u) (keep)
local notation "coord" i:arg => (t₀) (integralSignedCellCoordinate s (p+n+2) a (u) i)
local notation "weight" => coord (u)
local notation "value" => coord ((0 : Fin 2).natAdd (p+n))
local notation "et" => (KummerSign.cover_finiteEtale (weight) ((integralSignedCell_units s (p+n+2) a (u)).2.map (t₀))
  (by simpa only [map_ofNat] using (integralSignedCell_units s (p+n+2) a (u)).1.map (t₀))).1
local instance baseScalar : Algebra k (S₀) := Algebra.compHom (S₀) (algebraMap k K)
local instance cellExtension : Algebra K (T₀) := ((b₀).comp (algebraMap K (S₀))).toAlgebra
local instance cellScalar : Algebra k (T₀) := Algebra.compHom (T₀) (algebraMap k K)
local instance cellTower : IsScalarTower k K (T₀) := IsScalarTower.of_algebraMap_eq' rfl

/-- The parameter functions on the genuine pushout cell, over the
original scalar field, with the structure map through the localized
component ring. -/
def originalParameterCell_coordinates : Poly K p →ₐ[K] (T₀) where
  __ := (b₀).comp (c₀)
  commutes' _ := rfl

private theorem originalParameterCell_on (z : X₀) :
    Q.asIdeal ≤ ((sp (c₀)) z).asIdeal ∧ h ∉ ((sp (c₀)) z).asIdeal := by
  refine ⟨fun w hw ↦ ?_,?_⟩
  · change algebraMap (A₀) (S₀) (Ideal.Quotient.mk Q.asIdeal w) ∈ z.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hw,map_zero]
    exact z.asIdeal.zero_mem
  · exact z.asIdeal.notMem_of_isUnit (IsLocalization.Away.algebraMap_isUnit (S:=S₀) (Ideal.Quotient.mk Q.asIdeal h))

private theorem originalParameterCell_baseSquare :
    IsPullback (sp (t₀)) (sp (b₀)) (old) (sp (originalComponentParameterMap s θ Q h)) := by
  have sq := originalParameterCell_parameterSquare s a θ Q h
  rwa [← Spec.map_comp] at sq

variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "L" l:arg => characterOrderLevel ι ψ ((l:ℕ)+1)

/-- On each inhabited cell this uses one morphism, compactification,
phase, quadratic sign and character order for every precision and both
characteristic ranges. -/
def originalParameterCellOrderData : Prop :=
  ∀ [Nontrivial (T₀)] (B : BigEtaleSite.{0}) (hB : B.Contains (X₀))
    (J : CompactificationOf (Over.mk (sp (b₀)))),
    let V := B.obj (X₀) hB
    (∀ (Z : Scheme.{0}) (v : Z ⟶ V.obj) (l : ℕ) (i : ℤ), IsFiniteTypeLocallyConstant (L l) Z.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (L l) v).obj
        (signedOrderCompactCohomology (weight) (et) (value) B V (sp (b₀)) J ι ψ l i))) ∧
    ∀ (Z : B.Scheme) [ConnectedSpace Z.obj] (v : Z.obj ⟶ V.obj) (x y : GeometricPoint Z.obj) (i : ℤ),
      geometricSignedFibreRank ι (weight) (et) (value) B V (sp (b₀)) J ψ (x.map v) i =
        geometricSignedFibreRank ι (weight) (et) (value) B V (sp (b₀)) J ψ (y.map v) i

/-- The two ways of proving local constancy specialize to the same
original parameter cell. All structural maps are forced by the pushout. -/
theorem originalParameterCellOrderData_of_cut (live : h ∉ Q.asIdeal) (odd : ringChar k ≠ 2)
    (cut : integralCellOriginalOrderLisseOn s a ι ψ θ Q h ∨ integralOriginalCellPhaseLisse s a θ Q h k) :
    originalParameterCellOrderData s a θ Q h ι ψ := by
  intro _ B hB J V
  have sq := originalParameterCell_baseSquare s a θ Q h
  have : IsDomain (S₀) := Localization.Away.isDomain (fun eq ↦ live (Ideal.Quotient.eq_zero_iff_mem.mp eq))
  let f : (S₀) →ₐ[k] (T₀) := { (b₀) with commutes' := fun _ ↦ rfl }
  have tower : ∀ (Z : Scheme.{0}) (v : Z ⟶ V.obj) (l : ℕ) (i : ℤ), IsFiniteTypeLocallyConstant (L l)
      Z.smallEtaleTopology ((etaleModuleInverseImage.{0,0} (L l) v).obj
        (signedOrderCompactCohomology (weight) (et) (value) B V (sp (b₀)) J ι ψ l i)) := by
    rcases cut with small | large
    · intro Z v l i
      apply Katz.finiteTypeLisse_inverseImage
      let w := originalParameterCell_coordinates s a θ Q h
      apply small (X₀) (sp (c₀)) (originalParameterCell_on Q h) (T₀) (t₀) (sp (b₀)) w
      · rw [← Spec.map_comp]; rfl
      · rwa [← Spec.map_comp]
    · exact fun Z v l i ↦ integralOriginalCellPhaseLisse.parameterTower s a θ Q h k (t₀) f sq large
        B hB J ι ψ odd v l i
  refine ⟨tower,?_⟩
  intro Z _ v x y i
  have fp := integralSignedCellProjection_finitePresentation s a (u) (keep)
  have : LocallyOfFinitePresentation (sp (b₀)) := MorphismProperty.of_isPullback (P:=@LocallyOfFinitePresentation) sq fp
  exact signedStratum_fibreOrderRank_eq ι ψ (weight) (et) (value) B V (sp (b₀)) J Z v i
    (fun l ↦ tower Z.obj v l i) x y

/-- If the pushout cell is empty, every finite coefficient has zero
compact image in every degree on the same parameter open. -/
theorem originalParameterCell_emptyCompact [Subsingleton (T₀)] (Λ : Type) [CommRing Λ] [Finite Λ]
    (J : CompactificationOf (Over.mk (sp (b₀)))) (F : EtaleModules.{0,0} Λ (Spec (T₀))) (i : ℤ) :
    IsZero (PhasePair.relativeCompactCohomology Λ (sp (b₀)) J F i) := by
  have : IsEmpty (Spec (T₀)) := inferInstanceAs (IsEmpty (PrimeSpectrum (T₀)))
  let H := DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLowerShriek.{0,0} (sp (b₀)) J Λ ⋙
    DerivedCategory.Plus.homologyFunctor _ i
  exact H.map_isZero (isZero_etaleModules_of_isEmpty Λ _ F)

end DimensionGrowth.Fourier
