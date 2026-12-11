/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperRowSpecialization
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzQuadricCubicFibres
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierPhasePullback

/-! Scalar extension of the actual quadric–cubic pencil and of its proper
rows, with the full coefficient-ring action at every finite precision. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize Sheaf.monoidalCategory
  isMonoidal_W_etaleModules MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K : Type} [Field k] [Field K] {n r : ℕ}
section Schemes
variable (P : ProjectivePencil k n r) (Q : ProjectivePencil K n r)
    (φ : Polynomial k →+* Polynomial K)

/-- Identification of the schemes, with the original fibre multiplicities,
for a map of parameter rings carrying one list of equations to the other. -/
theorem pencilEquations_cartesian
    (eqn : ∀ i, map φ (P.pencilEquations i) = Q.pencilEquations i) :
    ∃ a, IsPullback a Q.projection P.projection (Spec.map (CommRingCat.ofHom φ)) := by
  let := φ.toAlgebra
  let fs := fun i ↦ map φ (P.pencilEquations i)
  let hom := fun i ↦ (P.pencilEquations_homogeneous i).map φ
  let I := Marmon.equationsIdeal (Polynomial K) fs P.pencilDegrees hom
  have ideal : I = Q.ideal := by
    rw [← Q.pencilEquations_ideal]
    apply HomogeneousIdeal.toIdeal_injective
    change Ideal.span (Set.range fs) = Ideal.span (Set.range Q.pencilEquations)
    rw [show fs = Q.pencilEquations from funext eqn]
  let proj {A : Type} [CommRing A] (L : HomogeneousIdeal (homogeneousSubmodule (Fin (n+1)) A)) :=
    Proj.toSpecZero (quotientPieces L) ≫ Spec.map (CommRingCat.ofHom (algebraMap A ((quotientPieces L) 0)))
  change ∃ a, IsPullback a (proj Q.ideal) (proj P.ideal) _
  rw [← ideal,← P.pencilEquations_ideal]
  exact ⟨_,Marmon.fibreBaseProjection_isPullback (S := Polynomial K) P.pencilEquations P.pencilDegrees
    P.pencilEquations_homogeneous⟩
end Schemes

variable [Algebra k K] (q f : Poly k (n+1)) (v : Vec k n)
    (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3)
local notation "ι" => algebraMap k K
local notation "φ" => Polynomial.mapRingHom (ι)
local notation "u" => Spec.map (CommRingCat.ofHom (φ))
local notation "P" => quadricCubic q f v hq hf
local notation "Q" => quadricCubic (map (ι) q) (map (ι) f) (extendVec (ι) v) (hq.map _) (hf.map _)

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem quadricCubic_parameterCartesian : ∃ a, IsPullback a (Q).projection (P).projection (u) := by
  apply pencilEquations_cartesian
  have c {m : ℕ} (x : Poly k m) : map (φ) (map Polynomial.C x) = map Polynomial.C (map (ι) x) := by
    rw [map_map,map_map,Polynomial.mapRingHom_comp_C]
  intro i
  fin_cases i
  · exact c q
  · exact c f
  · change map (φ) (map Polynomial.C (rename (Fin.castAdd 1) (linForm v)) -
      C Polynomial.X * map Polynomial.C (X (Fin.last n))) =
      map Polynomial.C (rename (Fin.castAdd 1) (linForm (extendVec (ι) v))) - C Polynomial.X * map Polynomial.C (X (Fin.last n))
    simp only [map_sub,map_mul,map_C,Polynomial.coe_mapRingHom,Polynomial.map_X,map_X,map_rename]
    have l : map (ι) (linForm v) = linForm (extendVec (ι) v) := by simp only [linForm,map_sum,map_mul,map_C,map_X,extendVec]
    rw [c,l]

section Rows
variable {X X' Y Y' : Scheme.{0}} {f₀ : X ⟶ Y} [IsProper f₀] {u₀ : Y' ⟶ Y}
    {a : X' ⟶ X} {f₁ : X' ⟶ Y'} (sq : IsPullback a f₁ f₀ u₀) (R : Type) [CommRing R] [Finite R]

/-- Proper base change for the actual cohomology sheaves of the derived
unit, as modules over the original finite ring. -/
def properCoefficientRowBaseChange (i : ℕ) :
    (etaleModuleInverseImage.{0,0} R u₀).obj (properCoefficientRow f₀ R i) ≅ properCoefficientRow f₁ R i := by
  let unit := 𝟙_ (EtaleModules.{0,0} R X)
  let K₀ := (DerivedCategory.Plus.singleFunctor _ 0).obj unit
  have := isIso_etaleModuleDerivedBaseChange_of_isProper R f₀ sq K₀ (isTorsionPlus_of_finite R _ K₀)
  let U := etaleModuleInverseImage.{0,0} R a
  let pullUnit := U.mapIso (etaleModuleTensorUnitIso R X) ≪≫
    (etaleModuleInverseImageConstantIso R a).app _ ≪≫ (etaleModuleTensorUnitIso R X').symm
  let e := (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle U 0).app unit ≪≫
    (DerivedCategory.Plus.singleFunctor _ 0).mapIso pullUnit
  exact etaleModuleInverseImageHomologyIso R u₀ _ (i : ℤ) ≪≫ (DerivedCategory.Plus.homologyFunctor _ (i : ℤ)).mapIso
    (asIso ((etaleModuleDerivedBaseChange.{0,0} R f₀ f₁ u₀ a sq.w.symm).app K₀) ≪≫
      (etaleModuleDerivedDirectImage.{0,0} R f₁).mapIso e)
end Rows

/-- Every geometric proper row in the original affine chart descends to
the row of the arithmetic pencil, including at singular members. -/
def quadricCubic_orderRowBaseChange (R : Type) [CommRing R] [Finite R] (i : ℕ) :
    (etaleModuleInverseImage.{0,0} R (u)).obj (properCoefficientRow (P).projection R i) ≅
      properCoefficientRow (Q).projection R i :=
  properCoefficientRowBaseChange (quadricCubic_parameterCartesian (K := K) q f v hq hf).choose_spec R i

end DimensionGrowth.Katz.ProjectivePencil
