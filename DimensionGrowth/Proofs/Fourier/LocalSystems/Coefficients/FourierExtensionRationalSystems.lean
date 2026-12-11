/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionPrecisionComparison
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalOrderSystems

/-! Fourier on uniformly bounded universal lattices over the integer ring
of a finite extension, and on their localization at two. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard padicIntAlgebraOfRat
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable (k : Type) [Field k] (m : ℕ) (E : IntermediateField ℚ_[2] (PadicAlgCl 2))
    [FiniteDimensional ℚ_[2] E]
local notation "A" n:arg => extensionIntegerLevel E n
local notation "C" n:arg => vectorBoundedConstructible k m (A n)

abbrev extensionLatticeRestrict (n : ℕ) : (C n).FullSubcategory ⥤ (C (n+1)).FullSubcategory :=
  boundedConstructibleRestrict (extensionIntegerReduce E (Nat.le_succ n)) (Ideal.Quotient.factor_surjective _) k m
local notation "R" => extensionLatticeRestrict k m E
instance extensionLatticeRestrict_additive (n : ℕ) : ((R) n).Additive where
  map_add {X Y f g} := by
    apply (C (n+1)).ι.map_injective
    exact ((etaleModuleRestrictScalars (extensionIntegerReduce E (Nat.le_succ n)) _).mapDerivedCategoryPlus).map_add

/-- Uniform ordinary cohomological bounds on the integer-ring quotients. -/
abbrev extensionUniformBounds : ObjectProperty (CoefficientSystem (R)) :=
  fun X ↦ ∃ a b : ℤ, ∀ n, (X.level n).obj.IsGE a ∧ (X.level n).obj.IsLE b

instance extensionUniformBounds_closed : (extensionUniformBounds k m E).IsClosedUnderIsomorphisms where
  of_iso {X Y} e h := by
    obtain ⟨a,b,h⟩ := h
    refine ⟨a,b,fun n ↦ ?_⟩
    let t := (C n).ι.mapIso ((CoefficientSystem.evaluation n).mapIso e)
    let d i := (DerivedCategory.Plus.homologyFunctor _ i).mapIso t
    exact ⟨(DerivedCategory.Plus.isGE_iff ..).mpr (fun i hi ↦
      ((DerivedCategory.Plus.isGE_iff ..).mp (h n).1 i hi).of_iso (d i).symm),
      (DerivedCategory.Plus.isLE_iff ..).mpr (fun i hi ↦
      ((DerivedCategory.Plus.isLE_iff ..).mp (h n).2 i hi).of_iso (d i).symm)⟩

/-- The category of lattices over `O_E` is independent of the chosen
character. It uses all positive precisions, their actual transition maps,
and one pair of cohomological bounds for the whole tower. -/
abbrev extensionBoundedLattices : ObjectProperty (CoefficientSystem (R)) :=
  extensionUniformBounds k m E ⊓ CoefficientSystem.hasUniversalReductions (R)

local notation "P" => extensionBoundedLattices k m E
abbrev extensionRationalSystems := (binaryDenominators (P).FullSubcategory).Localization

variable [Fintype k] (B : BigEtaleSite.{0}) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (inc : characterCoefficientField ι ψ ≤ E) (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "χ" n:arg => extensionIntegerCharacter ι ψ E inc n
local notation "F" => fun n ↦ boundedConstructibleVectorTransform k m (A n) (χ n) B (fourierOriginLift k) j
local notation "σ" => fun n ↦ extensionIntegerBoundedFourierRestrict B ι ψ E inc m j (Nat.le_succ n)
local notation "G" => CoefficientSystem.transform (R) (F) (σ)
local notation "bound" => extensionUniformBounds k m E

private theorem boundedForward (X : CoefficientSystem (R)) (hx : bound X) : bound ((G).obj X) := by
  obtain ⟨a,b,h⟩ := hx
  exact ⟨a-m,b+m,fun n ↦ normalizedVector_amplitude k m (χ n)
    B (fourierOriginLift k) j (X.level n).obj a b (h n).1 (h n).2⟩

include odd nt in
/-- The transform preserves and reflects bounds uniform in the precision. -/
theorem extensionFourier_uniformBounds_iff (X : CoefficientSystem (R)) : (bound ((G).obj X)) ↔ (bound X) := by
  refine ⟨fun h ↦ ?_,boundedForward k m E B ι ψ inc j X⟩
  obtain ⟨a,b,square⟩ := boundedForward k m E B ι ψ inc j _ h
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  refine ⟨a,b,fun n ↦ ?_⟩
  obtain ⟨⟨⟨l,lo⟩,⟨u,hi⟩⟩,co⟩ := (X.level n).property
  let d := (u-l).toNat
  have z := normalizedVectorSquare_vanishes_iff k m (χ n) B (fourierOriginLift k) j
    IsCofiltered.nonempty.some (extensionIntegerCharacter_sum ι ψ E inc odd nt n)
    (extensionIntegerCardUnit ι ψ E inc odd n) (X.level n).obj l d ((DerivedCategory.Plus.isGE_iff ..).mpr lo)
    ((DerivedCategory.Plus.isLE_iff ..).mpr fun i h ↦ hi i (by dsimp [d] at h; omega)) (fun i _ _ ↦ co i)
  exact ⟨(DerivedCategory.Plus.isGE_iff ..).mpr (fun i hi ↦ (z i).mp ((DerivedCategory.Plus.isGE_iff ..).mp (square n).1 i hi)),
    (DerivedCategory.Plus.isLE_iff ..).mpr (fun i hi ↦ (z i).mp ((DerivedCategory.Plus.isLE_iff ..).mp (square n).2 i hi))⟩

/-- The normalized finite-level functors assemble to an equivalence of
bounded universal lattices over this extension's integer ring. -/
def extensionLatticeFourierEquivalence : (P).FullSubcategory ≌ (P).FullSubcategory := by
  have (n : ℕ) : ((F) n).IsEquivalence := extensionIntegerFourier_isEquivalence ι ψ E inc m B j odd nt n
  have := CoefficientSystem.transform_isEquivalence (R) (F) (σ)
  apply (G).asEquivalence.congrFullSubcategory
  funext X
  exact propext (and_congr (extensionFourier_uniformBounds_iff k m E B ι ψ inc j odd nt X)
    (CoefficientSystem.transform_universal_iff _ _ _ X))

local notation "T" => extensionLatticeFourierEquivalence k m E B ι ψ inc j odd nt
instance extensionLatticeFourier_additive : (T).functor.Additive where
  map_add {X Y f g} := by
    have (n : ℕ) : ((F) n).Additive := by
      let χn := χ n
      let o := fourierOriginLift k
      let ex := fourierVectorKernel_exact k m (A n) χn B o
      have := ex.1
      have := ex.2.1
      have := ex.2.2
      have : (normalizedVectorTransform k m (A n) χn B o j).Additive := by
        unfold normalizedVectorTransform fourierVectorIntegral integralTransform etaleModuleDerivedTensorRight
        infer_instance
      exact ⟨fun {X Y f g} ↦ (C n).ι.map_injective
        ((normalizedVectorTransform k m (A n) χn B o j).map_add (f := f.hom) (g := g.hom))⟩
    exact (P).ι.map_injective ((G).map_add (f := f.hom) (g := g.hom))

/-- Fourier acts on the rational category over the same extension for all
nontrivial characters with values in that extension. -/
def extensionRationalFourierEquivalence : extensionRationalSystems k m E ≌ extensionRationalSystems k m E :=
  binaryLocalizedEquivalence (T).functor

local notation "Q" => (binaryDenominators (P).FullSubcategory).Q

/-- The rational transform on this extension has the actual transformed
integral tower as its lattice, naturally in the input lattice. -/
def extensionRationalFourierLatticeSquare :
    (Q) ⋙ (extensionRationalFourierEquivalence k m E B ι ψ inc j odd nt).functor ≅ (T).functor ⋙ (Q) :=
  binaryLocalizedEquivalenceComparison (T).functor

end DimensionGrowth.Fourier
