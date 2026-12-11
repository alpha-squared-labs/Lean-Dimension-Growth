/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityFiniteCover
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteBoundaryStalk

/-! The unique geometric lift at reciprocal coordinate zero and the ordinary
cohomology stalk of the finite direct image at that lift. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
variable {A Ω : Type} [CommRing A] [Field Ω] (q : ℕ) (hq : 0 < q) (ξ : A) (y : Aˣ)
    (s : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of A)) (bd : (Spec.preimage s).hom ξ = 0)
local notation "P" => infinityFinitePolynomial q ξ y
local notation "T" => AdjoinRoot (P)
local notation "b" => Spec.algebraMap A (T)
local notation "φ" => (Spec.preimage s).hom

include hq bd in
private theorem rootAtInfinity : (P).eval₂ (φ) 0 = 0 := by
  simp [infinityFinitePolynomial,bd,zero_pow hq.ne']

/-- The lift obtained by evaluating the reciprocal root at zero. -/
def infinityBoundaryLift : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (T)) :=
  Spec.map (CommRingCat.ofHom (AdjoinRoot.lift (φ) 0 (rootAtInfinity q hq ξ y s bd)))

theorem infinityBoundaryLift_over : infinityBoundaryLift q hq ξ y s bd ≫ (b) = s := by
  rw [infinityBoundaryLift, ← Spec.map_comp]
  refine Eq.trans ?_ (Spec.map_preimage s)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact AdjoinRoot.lift_comp_of (rootAtInfinity q hq ξ y s bd)

include bd hq in
/-- Every lift of the boundary point into the finite cover has this root. -/
theorem infinityBoundaryLift_unique (v : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (T))) (hv : v ≫ (b) = s) :
    v = infinityBoundaryLift q hq ξ y s bd := by
  let f := (Spec.preimage v).hom
  have compat := congrArg (fun z => (Spec.preimage z).hom) hv
  change (Spec.preimage (v ≫ Spec.map _)).hom = _ at compat
  rw [Spec.preimage_comp, Spec.preimage_map] at compat
  change f.comp (AdjoinRoot.of (P)) = (φ) at compat
  let pt := infinityFinitePoints q ξ y (AlgHom.id A (T))
  have eq := congrArg f pt.val.equation
  rw [show pt.val.t = _ from infinityFinitePoints_t q ξ y (AlgHom.id A (T))] at eq
  have zero : f ((algebraMap A (T)) ξ) = 0 := (DFunLike.congr_fun compat ξ).trans bd
  rw [map_mul,zero,zero_mul,map_mul,map_pow] at eq
  have hz : f (AdjoinRoot.root (P)) = 0 := isNilpotent_iff_eq_zero.mp ⟨q,
    (pt.val.y.isUnit.map f).mul_left_inj.mp (by simpa using eq.symm)⟩
  calc
    v = Spec.map (CommRingCat.ofHom f) := (Spec.map_preimage v).symm
    _ = _ := by
      apply congrArg (fun z : (T) →+* Ω => Spec.map (CommRingCat.ofHom z))
      exact AdjoinRoot.ringHom_ext (compat.trans (AdjoinRoot.lift_comp_of (rootAtInfinity q hq ξ y s bd)).symm)
        (hz.trans (AdjoinRoot.lift_root (rootAtInfinity q hq ξ y s bd)).symm)

section Stalk
open Stacks.EtaleCohomology
attribute [local instance] HasDerivedCategory.standard
variable [Nontrivial A] (Λ : Type) [CommRing Λ] (z : GeometricPoint (Spec (CommRingCat.of A)))
    (zero : (Spec.preimage z.hom).hom ξ = 0)
local notation "lift₀" => infinityBoundaryLift q hq ξ y z.hom zero

/-- On the compactified reciprocal chart at zero every ordinary
cohomology stalk of the finite derived direct image is the upstairs
cohomology stalk at the explicit lift t = 0. -/
def infinityFiniteBoundaryStalkIso (L : DerivedCategory (EtaleModules.{0,0} Λ (Spec (.of (T))))) (n : ℤ) :
    (Scheme.pointSmallEtale z.hom).sheafFiber.obj ((DerivedCategory.homologyFunctor _ n).obj
      ((etaleModuleDerivedDirectImageUnbounded.{0,0} Λ (b)).obj L)) ≅
      (Scheme.pointSmallEtale (lift₀)).sheafFiber.obj ((DerivedCategory.homologyFunctor _ n).obj L) := by
  let U := Spec (CommRingCat.of (T))
  let S := Spec (CommRingCat.of A)
  let B := BigEtaleSite.ofSet ({U,S} : Set Scheme.{0})
  have hU : B.Contains U := BigEtaleSite.contains_ofSet _ (by simp)
  have hS : B.Contains S := BigEtaleSite.contains_ofSet _ (by simp)
  let f : B.obj U hU ⟶ B.obj S hS := ObjectProperty.homMk (b)
  have : Module.Finite A (T) := Module.Finite.of_basis (infinityFiniteBasis q ξ y hq)
  have : IsFinite (B.inclusion.map f) := (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap A (T)))).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  let l : GeometricLifts B f z := ⟨lift₀, infinityBoundaryLift_over q hq ξ y z.hom zero⟩
  exact finiteDerivedUniqueLiftStalkIso Λ B f z l
    (fun v => Subtype.ext (infinityBoundaryLift_unique q hq ξ y z.hom zero v.val v.property)) L n
end Stalk

end DimensionGrowth.Fourier
