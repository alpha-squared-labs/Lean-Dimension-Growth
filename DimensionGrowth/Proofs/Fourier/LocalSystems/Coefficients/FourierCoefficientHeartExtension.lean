/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierArithmeticCoefficientComparison
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierFreeCoefficientComplexes

/-! Extension of the arithmetic perverse heart along actual inclusions
of finite coefficient fields at the same positive integral precision. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Fintype k] (m : ℕ)
    {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)} [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F]
    (EF : E ≤ F) (odd : ringChar k ≠ 2) (n : ℕ)
local notation "A" K:arg => extensionIntegerLevel K n
local notation "t" K:arg => arithmeticExtensionPerverseTStructure k m K odd n
local notation "ρ" => extensionLevelInclusion EF n
local notation "hf" => (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (extensionLevelInclusion_faithfullyFlat EF n)).1
local notation "L" => boundedConstructibleFlatExtend (ρ) (hf) k m

/-- Every positive precision has a finite free basis of strictly positive rank. -/
theorem extensionLevelInclusion_positiveBasis :
    let := (ρ).toAlgebra
    ∃ d : ℕ, Nonempty (Fin d) ∧ Nonempty (Module.Basis (Fin d) (A E) (A F)) := by
  let := (ρ).toAlgebra
  have : Nontrivial (A E) := extensionIntegerLevel_nontrivial n
  have : Nontrivial (A F) := extensionIntegerLevel_nontrivial n
  have := extensionLevelInclusion_free EF n
  have : Module.Finite (A E) (A F) := Module.Finite.of_finite
  exact ⟨_,⟨⟨0,(Module.finrank_pos_iff_of_free ..).mpr inferInstance⟩⟩,⟨Module.finBasis (A E) (A F)⟩⟩

include odd in
/-- Positive free rank detects both halves of the arithmetic perverse
t-structure under extension to a larger coefficient field. -/
theorem extensionLevelInclusion_extendBounds (X : (vectorBoundedConstructible k m (A E)).FullSubcategory) (a : ℤ) :
    (vectorUpperCondition k m (A F) a ((L).obj X) ↔ vectorUpperCondition k m (A E) a X) ∧
    ((vectorUpperCondition k m (A F) a).rightOrthogonal ((L).obj X) ↔
      (vectorUpperCondition k m (A E) a).rightOrthogonal X) := by
  let := (ρ).toAlgebra
  obtain ⟨d,⟨i⟩,⟨b⟩⟩ := extensionLevelInclusion_positiveBasis EF n
  have : NeZero (2 : k) := ⟨Ring.two_ne_zero odd⟩
  exact ⟨vectorUpperCondition_freeExtend_iff b (hf) k m i X a,
    vectorLowerOrthogonal_freeExtend_iff b (hf) k m
      (extensionIntegerLevel_arithmeticPerverseTruncations k m n E)
      (extensionIntegerLevel_arithmeticPerverseTruncations k m n F) i X a⟩

omit [Fintype k] in
/-- Annihilation of a finite-level complex by a prescribed integer
is invariant under enlargement of the coefficient field. -/
theorem extensionLevelInclusion_extendAnnihilator_iff
    (X : (vectorBoundedConstructible k m (A E)).FullSubcategory) (a : ℕ) :
    a • 𝟙 ((L).obj X) = 0 ↔ a • 𝟙 X = 0 := by
  let := (ρ).toAlgebra
  obtain ⟨d,⟨i⟩,⟨b⟩⟩ := extensionLevelInclusion_positiveBasis EF n
  exact freeExtend_annihilator_iff b (hf) k m i X a

/-- Extending the coefficient field in either the unramified or the
ramified case preserves and reflects membership in the arithmetic heart. -/
theorem extensionLevelInclusion_extendHeart_iff (X : (vectorBoundedConstructible k m (A E)).FullSubcategory) :
    (t F).heart ((L).obj X) ↔ (t E).heart X := by
  change finiteMiddleSupport k m (A F) ((L).obj X) ↔ finiteMiddleSupport k m (A E) X
  exact and_congr (extensionLevelInclusion_extendBounds k m EF odd n X 0).1
    (extensionLevelInclusion_extendBounds k m EF odd n X (-1)).2

/-- Forward scalar extension between finite-precision perverse hearts. -/
@[expose] def arithmeticHeartCoefficientExtension : (t E).heart.FullSubcategory ⥤ (t F).heart.FullSubcategory :=
  (t F).heart.lift ((t E).heart.ι ⋙ (L)) (fun X ↦ (extensionLevelInclusion_extendHeart_iff k m EF odd n X.obj).mpr X.property)

/-- Forward extension and restriction retain their adjunction inside
the two arithmetic perverse hearts. -/
def arithmeticHeartCoefficientAdjunction :
    arithmeticHeartCoefficientExtension k m EF odd n ⊣ arithmeticHeartCoefficientRestriction k m EF odd n :=
  (boundedConstructibleFlatAdjunction (ρ) (hf) k m).restrictFullyFaithful
    (t E).heart.fullyFaithfulι (t F).heart.fullyFaithfulι (Iso.refl _) (Iso.refl _)

variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (inc : characterCoefficientField ι ψ ≤ E)
    (B : BigEtaleSite.{0}) (j : CompactificationOf (Over.mk (fourierVectorBase k m))) (nt : ψ ≠ 1)

/-- The Fourier comparison in the forward coefficient direction is an
isomorphism on the perverse hearts themselves. -/
def arithmeticHeartExtension_fourierIso :
    let H := arithmeticHeartCoefficientExtension k m EF odd n
    (arithmeticPerverseHeartFourier k m E odd n ι ψ inc B j nt).functor ⋙ H ≅
      H ⋙ (arithmeticPerverseHeartFourier k m F odd n ι ψ (inc.trans EF) B j nt).functor := by
  apply ((t F).heart.fullyFaithfulι.whiskeringRight _).preimageIso
  exact Functor.isoWhiskerLeft (t E).heart.ι
    (extensionLevelInclusion_extendFourierIso k m EF odd n ι ψ inc B j nt)

/-- At every common positive precision, simplicity after any prescribed
enlargement of the field of definition is preserved and reflected. -/
theorem arithmeticHeartFourier_simple_after_extension_iff (X : (t E).heart.FullSubcategory) :
    let H := arithmeticHeartCoefficientExtension k m EF odd n
    let G := (arithmeticPerverseHeartFourier k m E odd n ι ψ inc B j nt).functor
    Simple (H.obj (G.obj X)) ↔ Simple (H.obj X) := by
  let H := arithmeticHeartCoefficientExtension k m EF odd n
  let e := (arithmeticHeartExtension_fourierIso k m EF odd n ι ψ inc B j nt).app X
  exact (Simple.iff_of_iso e).trans (arithmeticPerverseHeartFourier_simple_iff k m F odd n ι ψ (inc.trans EF) B j nt (H.obj X))

end DimensionGrowth.Fourier
