/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactification
public import TauCeti.AlgebraicGeometry.Compactification.Product
public import TauCeti.AlgebraicGeometry.Compactification.SourceIso
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! An explicit relative compactification of any finite set of free variables over an
arbitrary coefficient ring, including nonreduced incidence strata. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
open scoped AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable (A : Type) [CommRing A]
local notation "g" => MvPolynomial.homogeneousSubmodule (Fin 2) A
local notation "Y" => (MvPolynomial.X 1 : MvPolynomial (Fin 2) A)
local notation "Z" => Away g Y

def polynomialLineCompactification :
    TauCeti.Compactification (Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))) := by
  have : Algebra.FiniteType (g 0) (MvPolynomial (Fin 2) A) :=
    Algebra.FiniteType.of_restrictScalars_finiteType A (g 0) _
  have : IsIso (CommRingCat.ofHom (algebraMap A (g 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (base_bijective A)
  have : IsProper (lineBase A) := inferInstanceAs (IsProper (Proj.toSpecZero g ≫ _))
  refine TauCeti.Compactification.ofHom (parameterLineChart A) (lineBase A) ?_
  rw [Category.assoc, ← Category.assoc (Proj.awayι ..), Proj.awayι_toSpecZero, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change chartEval A (algebraMap (g 0) Z (algebraMap A (g 0) x)) = Polynomial.C x
  rw [Away.lift_algebraMap]
  simp [SetLike.GradeZero.coe_algebraMap]

def affineLineCompactification : TauCeti.Compactification (𝔸(Fin 1; Spec (.of A)) ↘ Spec (.of A)) := by
  let B := CommRingCat.of A
  let u := MvPolynomial.uniqueAlgEquiv A (Fin 1)
  let e := (AffineSpace.SpecIso (Fin 1) B) ≪≫ Scheme.Spec.mapIso u.toRingEquiv.toCommRingCatIso.symm.op
  refine (polynomialLineCompactification A).precomp e.hom ?_
  rw [← e.eq_inv_comp]
  change _ = Spec.map (CommRingCat.ofHom u.toRingHom) ≫ (AffineSpace.SpecIso (Fin 1) B).inv ≫ _
  rw [AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun a ↦ (u.commutes a).symm

variable (S : Scheme.{0}) (d : ℕ)
local notation "pr" n:arg => (𝔸(Fin n; S) ↘ S)
abbrev freeTailProjection := AffineSpace.reindex (Fin.succ : Fin d → Fin (d+1)) S
abbrev freeHeadProjection := AffineSpace.reindex (fun _ : Fin 1 ↦ (0 : Fin (d+1))) S

def splitFreeCoordinates : 𝔸(Fin (d+1); S) ≅ pullback (pr d) (pr 1) where
  hom := pullback.lift (freeTailProjection S d) (freeHeadProjection S d) (by simp [freeTailProjection,freeHeadProjection])
  inv := AffineSpace.homOfVector (pullback.fst (pr d) (pr 1) ≫ pr d)
    (Fin.cons ((pullback.snd (pr d) (pr 1)).appTop (AffineSpace.coord S (0 : Fin 1)))
      (fun i ↦ (pullback.fst (pr d) (pr 1)).appTop (AffineSpace.coord S i)))
  hom_inv_id := by
    apply AffineSpace.hom_ext
    · simp [freeTailProjection]
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;>
        simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
          Fin.cons_zero, Fin.cons_succ, Scheme.Hom.id_appTop, CommRingCat.id_apply] <;>
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop] <;> simp [freeTailProjection,freeHeadProjection]
  inv_hom_id := by
    apply pullback.hom_ext
    · apply AffineSpace.hom_ext
      · simp [freeTailProjection]
      · intro i
        simp [freeTailProjection]
    · apply AffineSpace.hom_ext
      · simp [freeHeadProjection,pullback.condition]
      · intro i
        have eq : i = 0 := Subsingleton.elim _ _
        subst i
        simp [freeHeadProjection]

def coordinateCompactification (d : ℕ) : TauCeti.Compactification (𝔸(Fin d; Spec (.of A)) ↘ Spec (.of A)) := by
  induction d with
  | zero => exact TauCeti.Compactification.identity _
  | succ d ih =>
    refine (ih.prod (affineLineCompactification A)).precomp (splitFreeCoordinates (Spec (.of A)) d).hom ?_
    simp [splitFreeCoordinates,freeTailProjection]

/-- The chosen compactification of `Spec A[x₁,…,x_d] → Spec A` is the product of `d` copies of the projective line. -/
def polynomialSpaceCompactification (d : ℕ) :
    TauCeti.Compactification (Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* Poly A d))) :=
  (coordinateCompactification A d).precomp (AffineSpace.SpecIso (Fin d) (.of A)).inv
    (AffineSpace.SpecIso_inv_over _)

end DimensionGrowth.EndpointOrthogonality
