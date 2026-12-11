/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyShift
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionKernel
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierLevelSheafBasePoint

/-! The frequency shift on the bounded-below complexes used by the
Fourier integral transform. The correcting phase is applied on the input
before pulling the input back to the product. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ArtinSchreier
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] (k : Type) [Field k] [Fintype k] [Algebra k A]
    [ConnectedSpace (Spec (.of A))] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    (site : BigEtaleSite.{0}) (small : schemeSizeBelow site.cutoff (Spec (.of A)))
    (z : GeometricPoint (Spec (.of A)))
local notation "L" g:arg q:arg => artinSchreierLevelSheaf k A g Λ ψ site small z q
local notation "D" M:arg h:arg => etaleModuleDerivedTensorRight Λ M h

/-- Twisting by a phase on the affine input is an exact tensor functor. -/
theorem frequencyShift_exact (g : A) (q : (finiteEtaleFiberFunctor z).obj (cover k A g)) :
    IsExactTensorRight Λ (L g q) :=
  isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_artinSchreierLevelSheaf k A g Λ ψ site small z q)

variable (x y : A)
    (p : (finiteEtaleFiberFunctor z).obj (cover k A (-x)))
    (q : (finiteEtaleFiberFunctor z).obj (cover k A (x * (y + 1))))
    (o : (finiteEtaleFiberFunctor z).obj (cover k A (x*y)))
local notation "ex" g:arg t:arg => frequencyShift_exact k Λ ψ site small z g t

/-- The correction and the translated Fourier kernel compose to the
original Fourier kernel, naturally in every bounded-below complex. -/
def frequencyShift_derivedTwist :
    D (L (-x) p) (ex (-x) p) ⋙ D (L (x*(y+1)) q) (ex (x*(y+1)) q) ≅
      D (L (x*y) o) (ex (x*y) o) :=
  etaleModuleDerivedTensorRightTensorIso Λ (ex (-x) p) (ex (x*(y+1)) q) ≪≫
    etaleModuleDerivedTensorRightIsoOfIso Λ (frequencyShift_phase A k Λ ψ site small x y z p q o).some
      ((ex (-x) p).tensor Λ (ex (x*(y+1)) q)) (ex (x*y) o)

variable {U : Scheme.{0}} (h : Spec (.of A) ⟶ U)
    (N : EtaleModules.{0,0} Λ U) (hN : IsExactTensorRight Λ N)
local notation "pb" => etaleModuleDerivedInverseImagePlus.{0,0} Λ h
local notation "P" => etaleModuleInverseImage.{0,0} Λ h

/-- Pulling back an input twisted by the negative phase and then using the
shifted kernel agrees with the initial untwisted integrand. -/
def frequencyShift_inputTwist (e : (P).obj N ≅ L (-x) p) :
    (D N hN ⋙ (pb)) ⋙ D (L (x*(y+1)) q) (ex (x*(y+1)) q) ≅
      (pb) ⋙ D (L (x*y) o) (ex (x*y) o) := by
  have ht := ex (-x) p
  have ht' : IsExactTensorRight Λ ((P).obj N) := by
    let c := (tensoringRight _).mapIso e
    have c' : MonoidalCategory.tensorRight (L (-x) p) ≅ MonoidalCategory.tensorRight ((P).obj N) := c.symm
    let := ht.1
    let := ht.2.1
    let := ht.2.2
    exact ⟨Functor.additive_of_iso c', preservesFiniteLimits_of_natIso c', preservesFiniteColimits_of_natIso c'⟩
  let f := etaleModuleDerivedInverseImageTensorRightIso Λ h N hN ht' ≪≫
    Functor.isoWhiskerLeft (pb) (etaleModuleDerivedTensorRightIsoOfIso Λ e ht' ht)
  exact Functor.isoWhiskerRight f _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (pb) (frequencyShift_derivedTwist k Λ ψ site small z x y p q o)

section Affine
variable {B : Type} [CommRing B] [Algebra k B] [ConnectedSpace (Spec (.of B))]
    (φ : B →ₐ[k] A) (bsmall : schemeSizeBelow site.cutoff (Spec (.of B)))
    (zb : GeometricPoint (Spec (.of B))) (u : B)
    (qb : (finiteEtaleFiberFunctor zb).obj (cover k B (-u)))
local notation "L₀" => artinSchreierLevelSheaf k B (-u) Λ ψ site bsmall zb qb
local notation "c₀" => frequencyShift_exact k Λ ψ site bsmall zb (-u) qb
local notation "f" => Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "I" => etaleModuleDerivedInverseImagePlus.{0,0} Λ (f)

/-- Any affine input map realizes the correcting sheaf by pullback, with
independently chosen geometric base points. -/
def frequencyShift_affineInputTwist
    (p : (finiteEtaleFiberFunctor z).obj (cover k A (-(φ u))))
    (q : (finiteEtaleFiberFunctor z).obj (cover k A (φ u * (y + 1))))
    (o : (finiteEtaleFiberFunctor z).obj (cover k A (φ u * y))) :
    (D (L₀) (c₀) ⋙ (I)) ⋙ D (L (φ u * (y+1)) q) (ex (φ u * (y+1)) q) ≅
      (I) ⋙ D (L (φ u * y) o) (ex (φ u * y) o) := by
  apply frequencyShift_inputTwist k Λ ψ site small z (φ u) y p q o (f) (L₀) (c₀)
  have hneg := map_neg φ u
  suffices aux : ∀ (g : A), φ (-u) = g → ∀ (a : (finiteEtaleFiberFunctor z).obj (cover k A g)),
      Nonempty (((etaleModuleInverseImage.{0,0} Λ (f)).obj (L₀)) ≅ L g a) from (aux _ hneg p).some
  rintro _ rfl a
  exact nonempty_etaleModuleInverseImage_artinSchreierLevelSheaf_iso_of_basePoint B Λ ψ site bsmall φ small qb z a
end Affine

end DimensionGrowth.Fourier
