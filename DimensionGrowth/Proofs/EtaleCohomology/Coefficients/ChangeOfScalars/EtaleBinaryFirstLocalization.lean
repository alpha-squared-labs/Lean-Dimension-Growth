/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierGeneratorShapiroDeck
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteBoundaryFirst
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilFrobeniusEquivalence
public import Mathlib.Algebra.Module.ZMod

/-! The degree-one localization sequence of a punctured geometric curve,
with the maps from individual boundary functions and to ordinary cohomology.
All three terms retain their binary scalar action. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "R" => ZMod 2
local notation "M" => ModuleCat.of R R
local notation "Ab" => AddCommGrpCat.{0}
local notation "loc" j:arg => compactConstantLocalization j M
local notation "seq" j:arg => compactConstantLocalization_shortExact j M

abbrev binaryCompactFirst {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] : ModuleCat.{0} R :=
  moduleCohomology ((extensionByZero j R).obj (constantModTwoModule U)) 1

abbrev binaryOrdinaryFirst (X : Scheme.{0}) : ModuleCat.{0} R :=
  moduleCohomology (constantModTwoModule X) 1

def binaryOrdinaryFirstUnderlying (X : Scheme.{0}) :
    binaryOrdinaryFirst X ≃+ Sheaf.H.{0} (constantModTwoAbelian X) 1 :=
  ((Sheaf.functorH.{0} _ 1).mapIso (constantUnderlyingAbelian (X := X) M)).addCommGroupIsoToAddEquiv

variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]

/-- Forget compact support along the original open immersion. -/
def binaryFirstToOrdinary : binaryCompactFirst j →ₗ[R] binaryOrdinaryFirst X :=
  let h : binaryCompactFirst j →+ binaryOrdinaryFirst X :=
    (binaryOrdinaryFirstUnderlying X).symm.toAddMonoidHom.comp (Sheaf.H.map (loc j).f 1)
  h.toZModLinearMap 2

variable {K I : Type} [Field K] [IsAlgClosed K] [Finite I]
  (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] (idx : I ≃ {x : X // x ∉ Set.range j})
local notation "readGerms" => compactBoundaryCoordinates j f idx
local notation "δ" => Sheaf.H.δ (seq j) 0 1 rfl

/-- Connecting map on functions of the labelled geometric punctures. -/
def binaryFirstFromBoundary : (I → R) →ₗ[R] binaryCompactFirst j :=
  let h : (I → R) →+ binaryCompactFirst j := (δ).comp (readGerms).symm.toAddMonoidHom
  h.toZModLinearMap 2

theorem binaryFirstFromBoundary_eq_zero [IrreducibleSpace X] (v : I → R) :
    binaryFirstFromBoundary j f idx v = 0 ↔ ∃ a : R, ∀ i, v i = a := by
  let h := (ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₃' (seq j) 0 1 rfl)
  change δ ((readGerms).symm v) = 0 ↔ _
  constructor
  · intro hv
    obtain ⟨z,hz⟩ := (h ((readGerms).symm v)).mp hv
    obtain ⟨a,rfl⟩ := binaryGlobalConstant_surjective X z
    refine ⟨a,fun i ↦ ?_⟩
    have eq := congrArg (fun t ↦ readGerms t i) hz
    rw [(readGerms).apply_symm_apply] at eq
    exact eq.symm.trans (compactBoundaryCoordinates_constant j f idx a i)
  · rintro ⟨a,ha⟩
    apply (h _).mpr
    refine ⟨binaryGlobalConstant X a,(readGerms).injective (funext fun i ↦ ?_)⟩
    rw [(readGerms).apply_symm_apply]
    exact (compactBoundaryCoordinates_constant j f idx a i).trans (ha i).symm

theorem binaryFirstLocalization_exact :
    Function.Exact (binaryFirstFromBoundary j f idx) (binaryFirstToOrdinary j) := by
  let h := (ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₁' (seq j) 0 1 rfl)
  intro x
  change (binaryOrdinaryFirstUnderlying X).symm (Sheaf.H.map (loc j).f 1 x) = 0 ↔ _
  rw [AddEquiv.map_eq_zero_iff]
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := (h x).mp hx
    refine ⟨readGerms z,?_⟩
    change δ ((readGerms).symm (readGerms z)) = x
    rwa [AddEquiv.symm_apply_apply]
  · rintro ⟨v,rfl⟩
    exact (h _).mpr ⟨(readGerms).symm v,rfl⟩

include f idx in
theorem binaryFirstToOrdinary_surjective : Function.Surjective (binaryFirstToOrdinary j) := by
  have : Finite {x : X // x ∉ Set.range j} := Finite.of_equiv I idx
  have zero := (finiteBoundary_zeroOne j f).2
  intro x
  obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₂ (seq j) (binaryOrdinaryFirstUnderlying X x) (zero.elim _ 0)
  exact ⟨y, (congrArg (binaryOrdinaryFirstUnderlying X).symm hy).trans ((binaryOrdinaryFirstUnderlying X).symm_apply_apply x)⟩

variable (a : X ≅ X) (pres : ∀ x, x ∈ Set.range j ↔ a.hom x ∈ Set.range j)
local notation "rest" => isoRestriction a Ab
local notation "unitMap" => isoRestrictionConstant a Ab (AddCommGrpCat.of (ULift.{0} ℤ))
local notation "cmp" => compactConstantLocalizationAutomorphism j a pres
local notation "compactOp" => ParameterProjectiveLine.binaryCompactFirstPullback j a pres

/-- On ordinary binary cohomology the coefficient identification is the
inverse of pullback on literal constant sections. -/
def binaryOrdinaryFirstPullback : Module.End R (binaryOrdinaryFirst X) :=
  let e := binaryOrdinaryFirstUnderlying X
  let u := (Sheaf.H.map (inv (isoRestrictionConstant a Ab (AddCommGrpCat.of R))) 1).comp
    (Sheaf.H.pullback rest unitMap (constantModTwoAbelian X) 1)
  (e.symm.toAddMonoidHom.comp (u.comp e.toAddMonoidHom)).toZModLinearMap 2

theorem binaryFirstToOrdinary_pullback (x : binaryCompactFirst j) :
    binaryFirstToOrdinary j (compactOp x) = binaryOrdinaryFirstPullback a (binaryFirstToOrdinary j x) := by
  let e := binaryOrdinaryFirstUnderlying X
  let z := Sheaf.H.pullback rest unitMap (loc j).X₁ 1 x
  let w := (asIso (isoRestrictionConstant a Ab (AddCommGrpCat.of R))).symm
  have coeff : (cmp).hom.τ₂ = w.hom := iso_hom_eq_of_mono_binaryConstant (𝟙 (constantModTwoAbelian X))
    (ShortComplex.π₂.mapIso cmp) w
  change e.symm (Sheaf.H.map (loc j).f 1 (Sheaf.H.map (cmp).hom.τ₁ 1 z)) =
    e.symm (Sheaf.H.map w.hom 1 (Sheaf.H.pullback rest unitMap (loc j).X₂ 1
      (e (e.symm (Sheaf.H.map (loc j).f 1 x)))))
  apply congrArg e.symm
  rw [e.apply_symm_apply,Sheaf.H.pullback_naturality,← coeff]
  exact (Sheaf.H.map_comp_apply (cmp).hom.τ₁ (loc j).f z).symm.trans
    ((congrArg (fun v ↦ Sheaf.H.map v 1 z) (cmp).hom.comm₁₂).trans
      (Sheaf.H.map_comp_apply ((rest).map (loc j).f) (cmp).hom.τ₂ z))

/-- The function entering the boundary map is pulled back by the actual
permutation of geometric punctures, including ramified points. -/
theorem binaryFirstFromBoundary_pullback (τ : I → I)
    (points : ∀ i, a.hom (idx i).val = (idx (τ i)).val) (v : I → R) :
    compactOp (binaryFirstFromBoundary j f idx v) = binaryFirstFromBoundary j f idx (v ∘ τ) := by
  let φ := (cmp).hom
  let z := (readGerms).symm v
  change Sheaf.H.map φ.τ₁ 1 (Sheaf.H.pullback rest unitMap _ 1 (δ z)) = δ ((readGerms).symm (v ∘ τ))
  rw [Sheaf.H.map_pullback_δ rest unitMap (seq j) (seq j) φ]
  apply congrArg δ
  apply (readGerms).injective
  rw [(readGerms).apply_symm_apply]
  funext i
  change readGerms _ i = v (τ i)
  rw [← show readGerms z = v from (readGerms).apply_symm_apply v]
  let s := geometricPoint (idx i).val
  have hs : s default = (idx i).val := geometricPoint_image _
  have ht : (s ≫ a.hom) default = (idx (τ i)).val := (congrArg a.hom hs).trans (points i)
  have : IsIso φ.τ₃ := inferInstanceAs (IsIso (ShortComplex.π₃.mapIso cmp).hom)
  apply (show ∀ u v : R, (u = 0 ↔ v = 0) → u = v by decide)
  rw [compactBoundaryCoordinates_zero_iff j f idx i s hs,
    compactBoundaryCoordinates_zero_iff j f idx _ (s ≫ a.hom) ht,globalEtaleGerm_natural]
  let e := asIso ((Scheme.pointSmallEtale s).sheafFiber.map φ.τ₃)
  exact e.addCommGroupIsoToAddEquiv.map_eq_zero_iff.trans (isoRestriction_germ_zero_iff a s (loc j).X₃ z)

end DimensionGrowth.EtaleCompactSections
