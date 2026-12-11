/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierFixedFieldGenericSheets

/-! The generic fibre of a coset cover with its specified equivariant sheets,
including nonnormal subgroups. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped IntermediateField
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier EtaleCompactSections.ParameterProjectiveLine EtaleCompactSections
attribute [local instance] MvPolynomial.gradedAlgebra CurveReduction.ring CurveReduction.localRing
  CurveReduction.coefficients CurveReduction.residueFinite CurveReduction.residueCharacteristic
  CurveReduction.additive CurveReduction.moduleSpace CurveReduction.free CurveReduction.finite
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
  (C : CommonConductorCover Q) (H : Subgroup (C.N ≃ₐ[RatFunc (Alg k)] C.N))
  (B : SubgroupPermutationCover D C H)
local notation "F₀" => RatFunc (Alg k)
local notation "L₀" => GenericPoint (Alg k)
local notation "Ω" => AlgebraicClosure (F₀)
local notation "f₀" => puncturedLineGenericPoint (Alg k) (U := (coordinatePuncturedLine (Alg k) P).toScheme) D.u
local notation "x₀" => algebraicClosureGeometricPoint (F₀) (Ω)
local notation "π₀" => galoisEquivEtaleFundamentalGroup (F₀) (L₀) (Ω)
local notation "res" => AlgEquiv.restrictNormalHom (F := F₀) (K₁ := L₀) C.N
local notation "M" => IntermediateField.fixedField H
local notation "A" => fixedFieldSpecCover C.N H
local notation "V" => (finiteEtaleBaseChange (f₀)).obj B.cover

/-- The pullback to the original coordinate field is the finite étale spectrum of
the fixed field of the very same subgroup acting on the sheets. -/
theorem SubgroupPermutationCover.genericFibreIso : Nonempty ((A) ≅ (V)) := by
  let v : (finiteEtaleFiberFunctor (x₀)).obj (V) ≃ (finiteEtaleFiberFunctor (curveGeometricGenericPoint (Alg k) D.u)).obj B.cover := finiteEtaleFiberProjectionEquiv (f₀) (x₀) B.cover
  let a := fixedFieldGeometricSheets C.N H (Ω)
  let e := (a.symm.trans B.sheets.symm).trans v.symm
  have comm (σ : EtaleFundamentalGroup (Spec (.of (F₀))) (x₀)) t :
      e (σ • t) = σ • e t := by
    obtain ⟨s,rfl⟩ := (π₀).surjective σ
    obtain ⟨u,rfl⟩ := a.surjective t
    apply (v.trans B.sheets).injective
    have ha := fixedFieldGeometricSheets_equivariant C.N H (Ω) s u
    change (π₀) s • a u = a ((res) s • u) at ha
    rw [ha]
    change B.sheets (v (e (a ((res) s • u)))) = B.sheets (v ((π₀) s • e (a u)))
    have pv : v ((π₀) s • e (a u)) = curveGenericMonodromy (Alg k) D.u s • v (e (a u)) :=
      etaleFundamentalGroupMap_finiteEtaleFiberProjection (f₀) (x₀) B.cover ((π₀) s) _
    rw [pv,B.equivariant]
    simp [e]
  obtain ⟨g,hg⟩ := exists_hom_of_equivariant (x₀) e comm
  have : (finiteEtaleFiberFunctor (x₀)).ReflectsIsomorphisms :=
    (Stacks.FundamentalGroup.isGaloisCategory_finiteEtaleFiberFunctor (x₀)).reflectsIsomorphisms
  have : IsIso ((finiteEtaleFiberFunctor (x₀)).map g) := (ConcreteCategory.isIso_iff_bijective _).mpr
    (by
      change Function.Bijective (fun y ↦ (finiteEtaleFiberFunctor (x₀)).map g y)
      rw [show (fun y ↦ (finiteEtaleFiberFunctor (x₀)).map g y) = e from funext hg]
      exact e.bijective)
  have : IsIso g := isIso_of_reflects_iso g (finiteEtaleFiberFunctor (x₀))
  exact ⟨asIso g⟩

/-- The generic square is cartesian on schemes before taking function fields. -/
theorem SubgroupPermutationCover.genericFixedFieldSquare :
    ∃ t : Spec (.of (M)) ⟶ B.cover.left,
      IsPullback t (Spec.map (CommRingCat.ofHom (algebraMap (F₀) (M)))) B.cover.hom (f₀) := by
  let e := (B.genericFibreIso D C H).some
  let r := e.hom.left
  have : IsIso r := inferInstanceAs (IsIso e.hom.left)
  have comp : r ≫ pullback.snd B.cover.hom (f₀) = Spec.map (CommRingCat.ofHom (algebraMap (F₀) (M))) :=
    MorphismProperty.Over.w e.hom
  refine ⟨r ≫ pullback.fst _ _,IsPullback.of_iso_pullback ⟨?_⟩ (asIso r) rfl comp⟩
  rw [Category.assoc,pullback.condition,←Category.assoc,comp]

end DimensionGrowth.Fourier
