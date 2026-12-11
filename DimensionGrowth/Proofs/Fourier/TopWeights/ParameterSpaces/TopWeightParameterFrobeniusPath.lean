/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyTowerFrobenius
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalCurveEndomorphism

/-! A surjective evaluation of an affine chart identifies its field of
values with the residue field. Comparing the two algebraic closures
gives a path realizing the prescribed closed-point Frobenius. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {K R E : Type} [Field K] [Finite K] [CommRing R] [Algebra K R]
    [Field E] [Fintype E] [Algebra K E] [ConnectedSpace (Spec (.of R))]
    [LocallyOfFiniteType (Spec.algebraMap K R)] (x : GeometricPoint (Spec (.of R)))
    (a : R →ₐ[K] E) (onto : Function.Surjective a)
local notation "X₀" => Spec (.of R)
local notation "f₀" => Spec.algebraMap K R
local notation "v₀" => Spec.map (CommRingCat.ofHom a.toRingHom)

include onto in
/-- For a surjective evaluation one may choose the path in the definition
of parameter Frobenius so that it is exactly the standard geometric
Frobenius element of the underlying closed point. -/
theorem exists_parameterFrobeniusPath_eq_closed (p q : ℕ) [Fact p.Prime] [CharP E p]
    (card : Fintype.card E = p^q) :
    ∃ t : finiteEtaleFiberFunctor (Stacks.Frobenius.rationalGeometricPoint (Alg E) (v₀)) ≅ finiteEtaleFiberFunctor x,
      parameterFrobeniusElement x p q card (v₀) t =
        geometricFrobeniusFamily (f₀) x (affineEvaluationClosedPoint a) := by
  let y := affineEvaluationClosedPoint a
  let κ := (X₀).residueField y.val
  let v : fieldValuedPoints (f₀) E := Spec.homEquivAlgHom.symm a
  let s : CommRingCat.of κ ⟶ CommRingCat.of E := (fieldValuedPointsEquiv (f₀) E v).2.val
  have factors : Spec.map s ≫ (X₀).fromSpecResidueField y.val = (v₀) :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField E _ v.val
  have read : Spec.preimage ((X₀).fromSpecResidueField y.val) ≫ s = CommRingCat.ofHom a.toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage]
    exact factors
  have bij : Function.Bijective s.hom := ⟨s.hom.injective,by
    intro e
    obtain ⟨r,hr⟩ := onto e
    exact ⟨(Spec.preimage ((X₀).fromSpecResidueField y.val)).hom r,
      (congrArg (fun h : CommRingCat.of R ⟶ CommRingCat.of E ↦ h.hom r) read).trans hr⟩⟩
  let := finite_residueField (f₀) y.val y.property
  let : Algebra κ E := s.hom.toAlgebra
  let : Module.Finite κ E := Module.Finite.of_finite
  let : Algebra.IsAlgebraic κ E := Algebra.IsAlgebraic.of_finite κ E
  let Ω := AlgebraicClosure κ
  let Ω' := Alg E
  let τ : Ω' ≃ₐ[κ] Ω := IsAlgClosure.equiv κ Ω' Ω
  let z₁ := geometricPointAt (X₀) y.val
  let z₂ := Stacks.Frobenius.rationalGeometricPoint Ω' (v₀)
  let γ : z₁.source ≅ z₂.source := Scheme.Spec.mapIso τ.toRingEquiv.toCommRingCatIso.op
  have hγ : γ.hom ≫ z₂.hom = z₁.hom := by
    change Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap E Ω')) ≫
      (v₀) = Spec.map (CommRingCat.ofHom (algebraMap κ Ω)) ≫ (X₀).fromSpecResidueField y.val
    rw [← factors,← Category.assoc,← Category.assoc,← Spec.map_comp,← Spec.map_comp]
    congr 2
    ext c
    exact τ.commutes c
  let α := residueGeometricFrobenius (X₀) y.val
  let β := arithmeticFrobenius E Ω' p q card
  let A := (specRingEquivIso α.toRingEquiv).asIso
  let B := (specRingEquivIso β.symm.toRingEquiv).asIso
  have hA : A.hom ≫ z₁.hom = z₁.hom := (frobeniusPointHom (X₀) y.val).comm
  have hB : B.hom ≫ z₂.hom = z₂.hom := (galoisPointHom Ω' β.symm (v₀)).comm
  have hcard : Nat.card κ = Fintype.card E := (Nat.card_congr (Equiv.ofBijective s.hom bij)).trans Nat.card_eq_fintype_card
  have hc : A.hom ≫ γ.hom = γ.hom ≫ B.hom := by
    change Spec.map (CommRingCat.ofHom α.toRingHom) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map (CommRingCat.ofHom β.symm.toRingHom)
    rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
    congr 2
    refine RingHom.ext fun z ↦ α.symm.injective ?_
    change α.symm (α (τ z)) = α.symm (τ (β.symm z))
    rw [AlgEquiv.symm_apply_apply,residueGeometricFrobenius_symm_apply,hcard,← map_pow]
    rw [← arithmeticFrobenius_apply E Ω' p q card]
    exact congrArg τ (β.apply_symm_apply z).symm
  let t := (nonempty_finiteEtaleFiberFunctorIso (X₀) z₁ x).some
  let e := GeometricPoint.fiberFunctorIsoOfSourceIso z₁ z₂ γ hγ
  have id₁ : z₁.sourceAutElement A hA = (frobeniusDataOfPath x y t).localElement⁻¹ := by
    apply Aut.ext
    apply Iso.ext
    rw [inv_localElement_hom]
    rfl
  have path := etaleFundamentalGroupMulEquiv_fiberFunctorIsoOfSourceIso_sourceAutElement z₁ z₂ γ hγ A B hA hB hc
  refine ⟨e ≪≫ t,?_⟩
  change etaleFundamentalGroupMulEquiv (e ≪≫ t) (z₂.sourceAutElement B hB) = _
  rw [etaleFundamentalGroupMulEquiv_trans,path,id₁]
  exact map_inv _ _

end DimensionGrowth.Deligne
