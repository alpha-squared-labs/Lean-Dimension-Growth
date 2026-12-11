/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveFibreValuations
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPunctureStalkOrder
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierCosetValuationBranches

/-! At each original coordinate puncture the geometric branches of a
subgroup quotient are its decomposition-group orbits of sheets. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped IntermediateField Pointwise
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier EtaleCompactSections.ParameterProjectiveLine EtaleCompactSections
open FixedSquareEllipticOpen Stacks.AlgebraicGeometry.ProjPolyChart Stacks.EtaleCohomology Stacks.Curves
attribute [local instance] MvPolynomial.gradedAlgebra CurveReduction.ring CurveReduction.localRing
  CurveReduction.coefficients CurveReduction.residueFinite CurveReduction.residueCharacteristic
  CurveReduction.additive CurveReduction.moduleSpace CurveReduction.free CurveReduction.finite
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def transportPlaces {A B K L : Type} [Field A] [Field B] [Field K] [Field L]
    (i : A →+* B) (j : K →+* L) (b : A ≃+* K) (e : B ≃+* L) (h : ∀ a, e (i a) = j (b a))
    (O : ValuationSubring K) (v : ValuationSubring A) (hv : v = O.comap b.toRingHom) :
    {W : ValuationSubring B // W.comap i = v} ≃ {W : ValuationSubring L // W.comap j = O} where
  toFun W := ⟨W.val.comap e.symm.toRingHom, by
    ext x
    obtain ⟨a,rfl⟩ := b.surjective x
    change e.symm (j (b a)) ∈ W.val ↔ b a ∈ O
    rw [←h,e.symm_apply_apply]
    change a ∈ W.val.comap i ↔ a ∈ O.comap b.toRingHom
    rw [W.property,hv]⟩
  invFun W := ⟨W.val.comap e.toRingHom, by
    ext a
    rw [hv]
    change e (i a) ∈ W.val ↔ b a ∈ O
    rw [h]
    change b a ∈ W.val.comap j ↔ _
    rw [W.property]⟩
  left_inv W := by
    apply Subtype.ext
    ext a
    change e.symm (e a) ∈ W.val ↔ a ∈ W.val
    rw [e.symm_apply_apply]
  right_inv W := by
    apply Subtype.ext
    ext a
    change e (e.symm a) ∈ W.val ↔ a ∈ W.val
    rw [e.apply_symm_apply]

variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
  (C : CommonConductorCover Q) (H : Subgroup (C.N ≃ₐ[RatFunc (Alg k)] C.N))
  (B : SubgroupPermutationCover D C H)
local notation "F₀" => RatFunc (Alg k)
local notation "M" => IntermediateField.fixedField H
local notation "Y" => binaryProjectiveLine (Alg k)
local instance : ConnectedSpace B.cover.left := B.connected
local instance : ConnectedSpace ((𝟭 Scheme).obj B.cover.left) := B.connected
local instance : Nonempty B.cover.left := B.connected.toNonempty
local instance : IsIntegral (Y) := lineIntegral (Alg k)
local instance : IsProper (projToSpecCoeff (Alg k) 1) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff _ _
local instance : Smooth (projToSpecCoeff (Alg k) 1) := smooth_projToSpecCoeff _ _
local instance : IsCurve (Alg k) (projToSpecCoeff (Alg k) 1) := { topologicalKrullDim_eq_one := lineDimension _ }
variable (Z : CoverCompactification (Alg k) (projToSpecCoeff (Alg k) 1) D.u B.cover.hom)
local instance : IsIntegral Z.Vb := Z.isCurve.toIsVariety.toIsIntegral
local instance : IsDominant Z.fb := CoverCompactification.dominant_of_etale_cover D.u B.cover.hom Z
local instance : Z.Vb.IsSeparated := ⟨by rw [← terminal.comp_from Z.q]; infer_instance⟩
local notation "z₀" p:arg => (D.boundary p).val
local notation "W₀" p:arg => (C.w p).valuationSubring
local notation "G" => Gal(C.N/(F₀))

/-- The closed point of every geometric branch over this labelled puncture
has a DVR stalk in the specified compactification. -/
theorem SubgroupPermutationCover.punctureStalkDVR (p : P) (x : Z.Vb) (hx : Z.fb x = z₀ p) :
    IsDiscreteValuationRing (Z.Vb.presheaf.stalk x) := by
  apply IsCurve.isDiscreteValuationRing_stalk_of_isClosed (Alg k) Z.q
  apply Z.isClosed_compl
  rintro ⟨v,rfl⟩
  apply (D.boundary p).property
  exact ⟨B.cover.hom v,(congrArg (fun l : B.cover.left ⟶ (Y) ↦ l v) Z.w).symm.trans hx⟩

private theorem downstairsDVR (p : P) : IsDiscreteValuationRing ((Y).presheaf.stalk (z₀ p)) :=
  IsCurve.isDiscreteValuationRing_stalk_of_isClosed (Alg k) (projToSpecCoeff (Alg k) 1)
    (x := (z₀ p)) (by
      rw [show (z₀ p) = (Marmon.projectiveClosedPointEquiv p.val).val from rfl]
      exact (Marmon.projectiveClosedPointEquiv p.val).property)

include D in
private theorem coordinateRing_comap (p : P) :
    letI := downstairsDVR D p
    stalkFunctionValuation (Y) (z₀ p) =
      ((W₀ p).comap (algebraMap (F₀) C.N)).comap (primeParameterFunctionFieldEquiv (Alg k)).toRingHom := by
  let := downstairsDVR D p
  have ho : (W₀ p).comap (algebraMap (F₀) C.N) = (parameterPlace p.val).valuationSubring := by
    rw [← C.above p,ValuationSubring.comap_comap,← IsScalarTower.algebraMap_eq,D.above p]
  rw [ho]
  exact congrArg Valuation.valuationSubring (coordinatePoint_normalizedValuation (Alg k) p.val (z₀ p) rfl)

/-- One and the same fixed-field identification realizes every geometric
branch, with its actual stalk, over every prescribed coordinate place. -/
theorem SubgroupPermutationCover.punctureBranches :
    ∃ e : Z.Vb.functionField ≃+* (M),
      (∀ a : (Y).functionField, e (Z.fb.functionFieldMap.hom a) =
        algebraMap (F₀) (M) (primeParameterFunctionFieldEquiv (Alg k) a)) ∧
      ∀ p : P, ∃ b : {x : Z.Vb // Z.fb x = z₀ p} ≃
        Quotient (MulAction.orbitRel ((W₀ p).decompositionSubgroup (F₀)) ((G) ⧸ H)),
        ∀ x, letI := B.punctureStalkDVR D C H Z p x.val x.property
             (cosetOrbitsEquivValuationExtensions (W₀ p) H (b x)).val =
               (stalkFunctionValuation Z.Vb x.val).comap e.symm.toRingHom := by
  obtain ⟨e,he⟩ := B.compactFunctionField D C H Z
  refine ⟨e,he,fun p ↦ ?_⟩
  let := downstairsDVR D p
  let α := properFibreValuationsEquiv Z.fb (z₀ p) (B.punctureStalkDVR D C H Z p)
  let β := transportPlaces Z.fb.functionFieldMap.hom (algebraMap (F₀) (M))
    (primeParameterFunctionFieldEquiv (Alg k)) e he ((W₀ p).comap (algebraMap (F₀) C.N))
    (stalkFunctionValuation (Y) (z₀ p)) (coordinateRing_comap D C p)
  let γ := cosetOrbitsEquivValuationExtensions (W₀ p) H
  refine ⟨(α.trans β).trans γ.symm,fun x ↦ ?_⟩
  change (γ (γ.symm (β (α x)))).val = _
  rw [γ.apply_symm_apply]
  exact congrArg (fun v : ValuationSubring Z.Vb.functionField ↦ v.comap e.symm.toRingHom)
    (properFibreValuationsEquiv_apply Z.fb (z₀ p) _ x)

end DimensionGrowth.Fourier
