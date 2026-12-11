/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldRestrictionAdjunction
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleLevelComparison
import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierArithmeticCoefficientComparison
import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierFreeCoefficientComplexes
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionRationalSystems

/-! For finite endomorphism sets the actual universal reductions already
force existence of a compatible Fourier comparison after change of field.
This yields an objectwise rational comparison without presupposing a
natural comparison on towers. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] (m : ℕ) {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F] (EF : E ≤ F)
local notation "A" K:arg n:arg => extensionIntegerLevel K n
local notation "P" K:arg n:arg => vectorBoundedConstructible k m (A K n)
local notation "lat" K:arg => extensionBoundedLattices k m K
local notation "ρ" n:arg => extensionLevelInclusion EF n
local notation "flat" n:arg => (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (extensionLevelInclusion_faithfullyFlat EF n)).1
local notation "L" n:arg => boundedConstructibleFlatExtend (ρ n) (flat n) k m
local notation "U" n:arg => boundedConstructibleFiniteRingRestrict (ρ n) k m

/-- Finiteness of a single Hom set is preserved by any finite coefficient
enlargement at an integral precision, even for complexes of positive amplitude. -/
theorem extensionLevelInclusion_finiteHom (n : ℕ) (X Y : (P E n).FullSubcategory) [Finite (X ⟶ Y)] :
    Finite ((L n).obj X ⟶ (L n).obj Y) := by
  let := (ρ n).toAlgebra
  obtain ⟨d,_,⟨b⟩⟩ := extensionLevelInclusion_positiveBasis EF n
  obtain ⟨u,v,_,total⟩ := boundedConstructible_freeCoefficientSplitting b (flat n) k m Y
  let Z := (boundedConstructibleFiniteRingRestrict (algebraMap (A E n) (A F n)) k m).obj
    ((boundedConstructibleFlatExtend (algebraMap (A E n) (A F n)) (flat n) k m).obj Y)
  have : Finite (X ⟶ Z) := by
    apply Finite.of_injective (fun f : X ⟶ Z ↦ fun i : Fin d ↦ f ≫ v i)
    intro f g h
    have expand (z : X ⟶ Z) : ∑ i, (z ≫ v i) ≫ u i = z := by
      simp only [Category.assoc,← Preadditive.comp_sum,total]
      exact Category.comp_id z
    calc
      f = ∑ i, (f ≫ v i) ≫ u i := (expand f).symm
      _ = ∑ i, (g ≫ v i) ≫ u i := Finset.sum_congr rfl fun i _ ↦ congrArg (· ≫ u i) (congrFun h i)
      _ = g := expand g
  exact Finite.of_equiv _ ((boundedConstructibleFlatAdjunction (ρ n) (flat n) k m).homEquiv X ((L n).obj Y)).symm

variable [Fintype k] (B : BigEtaleSite.{0}) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (inc : characterCoefficientField ι ψ ≤ E) (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "T" K:arg h:arg => extensionLatticeFourierEquivalence k m K B ι ψ h j odd nt
local notation "G" K:arg h:arg => extensionRationalFourierEquivalence k m K B ι ψ h j odd nt
local notation "Q" K:arg => (binaryDenominators (lat K).FullSubcategory).Q
local notation "I" => extensionFieldChangeLattices k m EF
local notation "H" => extensionFieldChangeRational k m EF
local notation "J" K:arg h:arg n:arg => boundedConstructibleVectorTransform k m (A K n) (extensionIntegerCharacter ι ψ K h n) B (fourierOriginLift k) j

/-- At each precision only finiteness of endomorphisms of the original
input is needed. The resulting comparison respects every transition of the lattice. -/
theorem extensionLatticeFourier_compare_of_finiteEnd (X : (lat E).FullSubcategory)
    (finite : ∀ n, Finite (X.obj.level n ⟶ X.obj.level n)) :
    Nonempty ((I).obj ((T E inc).functor.obj X) ≅ (T F (inc.trans EF)).functor.obj ((I).obj X)) := by
  let Y := (I).obj ((T E inc).functor.obj X)
  let Z := (T F (inc.trans EF)).functor.obj ((I).obj X)
  let e (n : ℕ) : Y.obj.level n ≅ Z.obj.level n :=
    (extensionLevelInclusion_extendFourierIso k m EF odd n ι ψ inc B j nt).app (X.obj.level n)
  have count (n : ℕ) : Finite (Y.obj.level n ≅ Z.obj.level n) := by
    let W := (L n).obj (X.obj.level n)
    have := finite n
    have : Finite (W ⟶ W) := extensionLevelInclusion_finiteHom k m EF n _ _
    have := extensionIntegerFourier_isEquivalence ι ψ F (inc.trans EF) m B j odd nt n
    have : Finite (Z.obj.level n ⟶ Z.obj.level n) := Finite.of_surjective
      (fun f : W ⟶ W ↦ (J F (inc.trans EF) n).map f) (J F (inc.trans EF) n).map_surjective
    have : Finite (Y.obj.level n ⟶ Z.obj.level n) := Finite.of_equiv _ (Iso.homCongr (e n).symm (Iso.refl _))
    exact Finite.of_injective Iso.hom (fun _ _ h ↦ Iso.ext h)
  obtain ⟨v⟩ := (CoefficientSystem.nonempty_iso_iff_levels_of_finite Y.property.2 Z.property.2 count).mpr (fun n ↦ ⟨e n⟩)
  exact ⟨(lat F).isoMk v⟩

/-- On rational systems represented by these lattices, the normalized
Fourier transform commutes objectwise with the given coefficient enlargement. -/
theorem extensionRationalFourier_compare_of_finiteEnd (X : (lat E).FullSubcategory)
    (finite : ∀ n, Finite (X.obj.level n ⟶ X.obj.level n)) :
    Nonempty ((H).obj ((G E inc).functor.obj ((Q E).obj X)) ≅
      (G F (inc.trans EF)).functor.obj ((H).obj ((Q E).obj X))) := by
  obtain ⟨v⟩ := extensionLatticeFourier_compare_of_finiteEnd k m EF B ι ψ inc j odd nt X finite
  let ce := extensionRationalFourierLatticeSquare k m E B ι ψ inc j odd nt
  let cf := extensionRationalFourierLatticeSquare k m F B ι ψ (inc.trans EF) j odd nt
  let sq := extensionFieldChangeRationalSquare k m EF
  exact ⟨(H).mapIso (ce.app X) ≪≫ sq.app _ ≪≫ (Q F).mapIso v ≪≫
    (cf.app _).symm ≪≫ (G F (inc.trans EF)).functor.mapIso (sq.app X).symm⟩

/-- In the rational middle category, simplicity after a prescribed finite
coefficient enlargement is invariant under Fourier for every object with
such a lattice representative. -/
theorem rationalMiddleFourier_simple_after_extension_of_finiteEnd
    (Y : (extensionRationalMiddle k m E).FullSubcategory) (X : (lat E).FullSubcategory) (g : (Q E).obj X ≅ Y.obj)
    (finite : ∀ n, Finite (X.obj.level n ⟶ X.obj.level n)) :
    let extend := rationalMiddleCoefficientExtension k m EF
    let transform := extensionRationalMiddleFourier k m E B ι ψ inc j odd nt
    Simple (extend.obj (transform.functor.obj Y)) ↔ Simple (extend.obj Y) := by
  let V := rationalMiddleCoefficientExtension k m EF
  let TE := extensionRationalMiddleFourier k m E B ι ψ inc j odd nt
  let TF := extensionRationalMiddleFourier k m F B ι ψ (inc.trans EF) j odd nt
  obtain ⟨v⟩ := extensionRationalFourier_compare_of_finiteEnd k m EF B ι ψ inc j odd nt X finite
  let e : V.obj (TE.functor.obj Y) ≅ TF.functor.obj (V.obj Y) := (extensionRationalMiddle k m F).isoMk
    ((H).mapIso ((G E inc).functor.mapIso g.symm) ≪≫ v ≪≫ (G F (inc.trans EF)).functor.mapIso ((H).mapIso g))
  exact (Simple.iff_of_iso e).trans (simple_obj_iff TF.functor _)

omit [Fintype k] in
/-- A lattice concentrated in one ordinary degree at each precision
satisfies the finite-endomorphism test. The degrees may vary. -/
theorem extensionLattice_finiteEnd_of_concentrated (X : (lat E).FullSubcategory)
    (h : ∀ n, ∃ i : ℤ, (X.obj.level n).obj.IsGE i ∧ (X.obj.level n).obj.IsLE i) (n : ℕ) :
    Finite (X.obj.level n ⟶ X.obj.level n) := by
  obtain ⟨i,ge,le⟩ := h n
  have : Finite ((P E n).ι.obj (X.obj.level n) ⟶ (P E n).ι.obj (X.obj.level n)) :=
    finiteEnd_of_concentratedConstructible (A E n) (X.obj.level n).obj i ge le ((X.obj.level n).property.2 i)
  exact Finite.of_injective (P E n).ι.map (P E n).ι.map_injective

end DimensionGrowth.Fourier
