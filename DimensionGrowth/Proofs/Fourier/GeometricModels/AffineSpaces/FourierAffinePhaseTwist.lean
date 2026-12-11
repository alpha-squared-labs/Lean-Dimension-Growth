/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyShiftTwist
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorTransform

/-! The universal character evaluated at an element of an affine algebra.
Its exact twist commutes with affine pullback and adds phases under composition. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option maxHeartbeats 600000
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    (B : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
variable {A C : Type} [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))
local notation "ev" s:arg => sp (Polynomial.aeval (R := k) s)
local notation "L" => affineLineArtinSchreierSheaf k Λ ψ B o
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "P" f:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ f

/-- The universal character sheaf evaluated at an affine function. -/
@[expose] def affineFourierPhase (s : A) := (I (ev s)).obj (L)

/-- Exactness of tensor with the character pulled back by any affine function. -/
theorem affineFourierPhase_exact (s : A) : IsExactTensorRight Λ (affineFourierPhase k Λ ψ B o s) :=
  isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ _
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o))

/-- The exact bounded-below tensor functor of an affine phase. -/
@[expose] def affineFourierTwist (s : A) :=
  etaleModuleDerivedTensorRight Λ (affineFourierPhase k Λ ψ B o s) (affineFourierPhase_exact k Λ ψ B o s)

local notation "phase" s:arg => affineFourierPhase k Λ ψ B o s
local notation "twist" s:arg => affineFourierTwist k Λ ψ B o s
local notation "ex" s:arg => affineFourierPhase_exact k Λ ψ B o s

omit [Fintype k] in
private theorem eval_comp (f : A →ₐ[k] C) (s : A) : (sp f) ≫ (ev s) = ev (f s) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change (f.comp (Polynomial.aeval s)).toRingHom = (Polynomial.aeval (f s)).toRingHom
  exact congrArg AlgHom.toRingHom (Polynomial.algHom_ext (by simp))

/-- Pulling back the character of s gives the character of its image. -/
def affineFourierPhase_pullback (f : A →ₐ[k] C) (s : A) : (I (sp f)).obj (phase s) ≅ phase (f s) :=
  ((etaleModuleInverseImageCompIso Λ (sp f) (ev s)).app (L)).symm ≪≫ eqToIso (by rw [eval_comp]; rfl)

/-- The addition law for the universal character over any affine test algebra. -/
theorem affineFourierPhase_add (s t : A) : Nonempty (phase s ⊗ phase t ≅ phase (s+t)) := by
  let R := MvPolynomial (Fin 2) k
  let x := (MvPolynomial.X (0 : Fin 2) : R)
  let y := (MvPolynomial.X (1 : Fin 2) : R)
  let φ : R →ₐ[k] A := MvPolynomial.aeval ![s,t]
  have hx : φ x = s := MvPolynomial.aeval_X ![s,t] 0
  have hy : φ y = t := MvPolynomial.aeval_X ![s,t] 1
  have fac (a : R) (b : A) (h : φ a = b) : (ev b) = (sp φ) ≫ (ev a) :=
    (congrArg (fun v : A => ev v) h.symm).trans (eval_comp k φ a).symm
  have connected (R₁ : Type) [CommRing R₁] [IsDomain R₁] : ConnectedSpace (Spec (.of R₁)) := inferInstance
  have := connected R
  exact nonempty_tensor_etaleModuleInverseImage_artinSchreierLevelSheaf_iso_of_basePoint
    (k := k) (A := Polynomial k) (A' := R) (Y := Spec (.of A)) (g := (Polynomial.X : Polynomial k)) (Λ := Λ) (ψ := ψ) (B := B) (hX := schemeSizeBelow_spec_polynomial k B)
    (hX' := schemeSizeBelow_spec_mvPolynomial k B (Fin 2)) (e := sp φ)
    (x₁ := affineLineOrigin k) (x₂ := affineLineOrigin k) (x₃ := affineLineOrigin k)
    (h₁ := ev s) (h₂ := ev t) (h₃ := ev (s+t))
    (Polynomial.aeval x) (Polynomial.aeval y) (Polynomial.aeval (x+y)) (by simp)
    (fac x s hx) (fac y t hy) (fac (x+y) (s+t) (by rw [map_add,hx,hy])) o o o

/-- Two successive twists have the sum phase on every bounded-below input. -/
def affineFourierTwist_add (s t : A) : twist s ⋙ twist t ≅ twist (s+t) :=
  etaleModuleDerivedTensorRightTensorIso Λ (ex s) (ex t) ≪≫
    etaleModuleDerivedTensorRightIsoOfIso Λ (affineFourierPhase_add k Λ ψ B o s t).some
      ((ex s).tensor Λ (ex t)) (ex (s+t))

/-- A twist before affine pullback is the twist by the pulled-back phase afterwards. -/
def affineFourierTwist_pullback (f : A →ₐ[k] C) (s : A) :
    twist s ⋙ P (sp f) ≅ P (sp f) ⋙ twist (f s) := by
  have flat := isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ (sp f)
    (isLocallyFreeEtaleModule_inverseImage Λ (ev s) (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o)))
  exact etaleModuleDerivedInverseImageTensorRightIso Λ (sp f) (phase s) (ex s) flat ≪≫
    Functor.isoWhiskerLeft _ (etaleModuleDerivedTensorRightIsoOfIso Λ
      (affineFourierPhase_pullback k Λ ψ B o f s) flat (ex (f s)))

end DimensionGrowth.Fourier
