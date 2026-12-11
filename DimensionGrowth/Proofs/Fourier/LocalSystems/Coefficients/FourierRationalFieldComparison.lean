/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierArithmeticConstructibleHom
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldChangeFiniteComparison

/-! The normalized Fourier transform commutes objectwise with every finite
enlargement of the field of coefficients on the whole rational lattice
category. Simplicity can be tested after every such enlargement. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Fintype k] (m : ℕ) {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F] (EF : E ≤ F)
    (B : BigEtaleSite.{0}) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (inc : characterCoefficientField ι ψ ≤ E) (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "lat" K:arg => extensionBoundedLattices k m K
local notation "Q" K:arg => (binaryDenominators (lat K).FullSubcategory).Q
local notation "I" => extensionFieldChangeLattices k m EF
local notation "H" => extensionFieldChangeRational k m EF
local notation "T" K:arg h:arg => extensionLatticeFourierEquivalence k m K B ι ψ h j odd nt
local notation "G" K:arg h:arg => extensionRationalFourierEquivalence k m K B ι ψ h j odd nt

/-- The comparison on the whole integral tower of each bounded universal lattice. -/
theorem extensionLatticeFourier_compare (X : (lat E).FullSubcategory) :
    Nonempty ((I).obj ((T E inc).functor.obj X) ≅ (T F (inc.trans EF)).functor.obj ((I).obj X)) := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  exact extensionLatticeFourier_compare_of_finiteEnd k m EF B ι ψ inc j odd nt X
    (fun n ↦ extensionIntegerLevel_finiteHom k m E n _ _)

/-- Every rational input has a compatible comparison after extending scalars. -/
theorem extensionRationalFourier_compare (Y : extensionRationalSystems k m E) :
    Nonempty ((H).obj ((G E inc).functor.obj Y) ≅ (G F (inc.trans EF)).functor.obj ((H).obj Y)) := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let X := (Q E).objPreimage Y
  let e := (Q E).objObjPreimageIso Y
  obtain ⟨v⟩ := extensionRationalFourier_compare_of_finiteEnd k m EF B ι ψ inc j odd nt X
    (fun n ↦ extensionIntegerLevel_finiteHom k m E n _ _)
  exact ⟨(H).mapIso ((G E inc).functor.mapIso e.symm) ≪≫ v ≪≫ (G F (inc.trans EF)).functor.mapIso ((H).mapIso e)⟩

/-- After any prescribed finite enlargement, the rational middle object
is simple exactly when its normalized Fourier transform is simple there. -/
theorem rationalMiddleFourier_simple_after_extension (Y : (extensionRationalMiddle k m E).FullSubcategory) :
    let extend := rationalMiddleCoefficientExtension k m EF
    let transform := extensionRationalMiddleFourier k m E B ι ψ inc j odd nt
    Simple (extend.obj (transform.functor.obj Y)) ↔ Simple (extend.obj Y) := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  exact rationalMiddleFourier_simple_after_extension_of_finiteEnd k m EF B ι ψ inc j odd nt Y
    ((Q E).objPreimage Y.obj) ((Q E).objObjPreimageIso Y.obj)
    (fun n ↦ extensionIntegerLevel_finiteHom k m E n _ _)

/-- A middle object defined over E stays simple at all its finite
coefficient enlargements inside the fixed algebraic closure. -/
def simpleAtAllFiniteExtensions (Y : (extensionRationalMiddle k m E).FullSubcategory) : Prop :=
  ∀ (K : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] K] (h : E ≤ K),
    Simple ((rationalMiddleCoefficientExtension k m h).obj Y)

/-- Fourier preserves and reflects simplicity tested over all finite
coefficient extensions simultaneously. -/
theorem rationalMiddleFourier_simpleAtAllFiniteExtensions (Y : (extensionRationalMiddle k m E).FullSubcategory) :
    simpleAtAllFiniteExtensions k m ((extensionRationalMiddleFourier k m E B ι ψ inc j odd nt).functor.obj Y) ↔
      simpleAtAllFiniteExtensions k m Y := by
  constructor
  · intro s K _ h
    exact (rationalMiddleFourier_simple_after_extension k m h B ι ψ inc j odd nt Y).mp (s K h)
  · intro s K _ h
    exact (rationalMiddleFourier_simple_after_extension k m h B ι ψ inc j odd nt Y).mpr (s K h)

end DimensionGrowth.Fourier
