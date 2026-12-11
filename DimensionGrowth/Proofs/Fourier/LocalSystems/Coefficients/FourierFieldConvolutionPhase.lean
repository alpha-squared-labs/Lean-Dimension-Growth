/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierDiagonalFunctor
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierGraphSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.KernelSupport

/-! Linear orthogonality for the convolution of the original finite-field
character on coordinate spaces over an arbitrary extension field. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.Blowup Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option Elab.async false
local instance (Λ : Type) [CommRing Λ] (X : Scheme.{0}) : HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) :=
  hasSheafifyEtale X Λ

variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (m : ℕ)
local notation "line" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k Ω)))
local notation "π" => fourierVectorBase Ω m
local notation "pair" => pullback (π) (π)
local notation "out" => vectorOuterProjection Ω m
local notation "phase" => vectorConvolutionPhase Ω m ≫ (line)

variable {A : Type} [CommRing A] [Algebra Ω A] [Algebra k A] [IsScalarTower k Ω A]
local notation "p" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin m) A))
local notation "ev" K:arg v:arg => Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := K) v).toRingHom)
local notation "slope" x:arg z:arg => ∑ i : Fin m, MvPolynomial.X i * MvPolynomial.C (x i + z i)

private theorem fieldPhase_eval (w : MvPolynomial (Fin m) A) : (ev Ω w) ≫ (line) = (ev k w) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    change Polynomial.aeval w (Polynomial.map (algebraMap k Ω) (Polynomial.C c)) = Polynomial.aeval w (Polynomial.C c)
    rw [Polynomial.map_C,Polynomial.aeval_C,Polynomial.aeval_C]
    exact (IsScalarTower.algebraMap_apply k Ω (MvPolynomial (Fin m) A) c).symm
  · change Polynomial.aeval w (Polynomial.map (algebraMap k Ω) Polynomial.X) = Polynomial.aeval w Polynomial.X
    rw [Polynomial.map_X,Polynomial.aeval_X,Polynomial.aeval_X]

/-- The sum phase in Ω-coordinates, evaluated over k, has coefficients
xᵢ+zᵢ on every affine Ω-algebra, with the same Cartesian middle fibre. -/
theorem fieldVectorConvolution_affinePhase (x z : Fin m → A) :
    ∃ a : Spec (.of (MvPolynomial (Fin m) A)) ⟶ tripleProduct (π) (π) (π),
      IsPullback a (p) (out) (vectorOuterPair Ω m x z) ∧ a ≫ (phase) = (ev k (slope x z)) := by
  obtain ⟨a,sq,h⟩ := vectorConvolution_affinePhase Ω m x z
  exact ⟨a,sq,by rw [← Category.assoc,h,fieldPhase_eval k Ω]⟩

variable [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "L" => affineLineArtinSchreierSheaf k Λ ψ B o
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "D" f:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ f
local notation "Sh" => EtaleModules.{0,0} Λ (pair)
local notation "ex" => isExactTensorRight_of_isLocallyFreeEtaleModule
  (isLocallyFreeEtaleModule_inverseImage Λ (phase) (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o))

/-- Compact integration in the middle Ω-variable of the original arithmetic sum
phase, on all bounded-below parameter complexes over the Ω outer pair. -/
@[expose] def fieldVectorMiddleIntegral (j : CompactificationOf (Over.mk (out))) :
    DerivedCategory.Plus (Sh) ⥤ DerivedCategory.Plus (Sh) :=
  (D (out)) ⋙ etaleModuleDerivedTensorRight Λ ((I (phase)).obj (L)) (ex) ⋙ derivedLowerShriek.{0,0} (out) j Λ
local notation "middle" j:arg => fieldVectorMiddleIntegral k Ω m Λ ψ B o j

/-- On a unit-slope chart the Ω-convolution vanishes for every bounded
constructible input on the Ω outer pair. -/
theorem fieldVectorConvolution_chartZero (x z : Fin m → A) (i : Fin m) (slopeUnit : IsUnit (x i + z i))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
    (j : CompactificationOf (Over.mk (out))) (M : DerivedCategory.Plus (Sh)) (lo : ℤ) (n : ℕ)
    (lower : M.IsGE lo) (upper : M.IsLE (lo+n))
    (co : ∀ d, lo ≤ d → d ≤ lo+n → IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor (Sh) d).obj M)) :
    IsZero ((D (vectorOuterPair Ω m x z)).obj ((middle j).obj M)) := by
  let v := fun i ↦ x i + z i
  let s := ev k ((∑ i : Fin m, MvPolynomial.X i * MvPolynomial.C (v i)) + MvPolynomial.C 0 : Poly A m)
  obtain ⟨a,sq,h⟩ := fieldVectorConvolution_affinePhase k Ω m x z
  have h' : a ≫ (phase) = s := by simpa only [s,v,map_zero,add_zero] using h
  let e := relativeKernel_baseChange sq (phase) s h' (L) (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o) j M
  obtain ⟨l,hb,fib⟩ := inverseImage_boundedFinite (vectorOuterPair Ω m x z) M lo n lower upper co
  exact (vectorPhase_relativeZeroOfFiniteStalks ψ B o v 0 i slopeUnit sum unit (j.baseChange sq) _ lo n l hb fib).of_iso e

/-- On the antidiagonal the Ω-convolution integral is ordinary compact affine
space integration, naturally on all bounded-below parameter complexes. -/
def fieldVectorMiddle_diagonalFunctor (j : CompactificationOf (Over.mk (out))) (jr : CompactificationOf (Over.mk (p)))
    (x : Fin m → A) :
    let b := vectorOuterPair Ω m x (-x)
    (middle j) ⋙ (D b) ≅ (D b) ⋙ (D (p)) ⋙ derivedLowerShriek.{0,0} (p) jr Λ := by
  let b := vectorOuterPair Ω m x (-x)
  let witness := fieldVectorConvolution_affinePhase k Ω m x (-x)
  let a := witness.choose
  have sq := witness.choose_spec.1
  let s := ev k (0 : MvPolynomial (Fin m) A)
  have h : a ≫ (phase) = s := witness.choose_spec.2.trans (by simp [s])
  have : LocallyOfFiniteType (p) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : QuasiCompact (p) := quasiCompact_of_compactSpace (p)
  let e := relativeKernel_baseChangeFunctor sq (phase) s h (L) (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o) j
  let t := etaleModuleDerivedTensorRightUnitIso Λ (affinePhase_zeroSheaf k Λ ψ B o (MvPolynomial (Fin m) A)).some (pivotExact ψ B o s)
  let G := derivedLowerShriek.{0,0} (p) (j.baseChange sq) Λ
  let c := isoOfIsTorsionPlusι (derivedLowerShriekCompactificationIso (p) (j.baseChange sq) jr Λ)
  exact e ≪≫ Functor.isoWhiskerLeft ((D b) ⋙ (D (p))) (Functor.isoWhiskerRight t G ≪≫ c)

end DimensionGrowth.Fourier
