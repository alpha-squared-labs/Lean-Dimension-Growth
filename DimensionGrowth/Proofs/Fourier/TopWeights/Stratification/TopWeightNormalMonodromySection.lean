/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedMonodromySection

/-! Normalize the marked section and present the construction intrinsically
on an affine variety, so that it can be iterated over varying finite fields. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Bertini.AffineFamily
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 700000

/-- Irreducibility of the twice-restricted cover identifies with
irreducibility after restriction along the composite map. -/
theorem irreducibleCover_comp {W Z X Y : Scheme.{0}} (u : W ⟶ Z) (p : Z ⟶ X) (g : Y ⟶ X)
    (h : IrreducibleSpace (pullback u (pullback.fst p g) : Scheme.{0})) :
    IrreducibleSpace (pullback (u ≫ p) g : Scheme.{0}) := by
  let s := (IsPullback.of_hasPullback u (pullback.fst p g)).flip.paste_horiz (IsPullback.of_hasPullback p g).flip
  exact (Scheme.homeoOfIso s.flip.isoPullback).irreducibleSpace_iff.mp h

/-- Take a normal affine marked section one dimension smaller over a
finite constant extension, keeping the original arithmetic cover irreducible. -/
theorem exists_normalMarkedMonodromySection (k : Type) [Field k] [Finite k] {X : Scheme.{0}} [IsAffine X]
    (f : X ⟶ Spec (.of k)) [IsVariety k f] [GeometricallyIrreducible f]
    (dim : 2 ≤ topologicalKrullDim X) (x v : closedPoints X)
    {Y : Scheme.{0}} [IsNormal Y] [ConnectedSpace Y] (g : Y ⟶ X) [IsFinite g] [Etale g] :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra k K)
      (W : Scheme.{0}) (c : W ⟶ Spec (.of K)) (u : W ⟶ X),
      IsAffine W ∧ IsVariety K c ∧ IsNormal W ∧ GeometricallyIrreducible c ∧ IsFinite u ∧
      u ≫ f = c ≫ Spec.algebraMap k K ∧ topologicalKrullDim W + 1 = topologicalKrullDim X ∧
      IrreducibleSpace (pullback u g : Scheme.{0}) ∧
      ∃ w t : closedPoints W, u w.val = x.val ∧ u t.val = v.val := by
  classical
  let R := Γ(X, ⊤)
  let e := X.isoSpec
  let φ := Spec.preimage (e.inv ≫ f)
  let : Algebra k R := φ.hom.toAlgebra
  have eq : structureMap k R = e.inv ≫ f := Spec.map_preimage _
  have : LocallyOfFiniteType (structureMap k R) := eq ▸ (locallyOfFiniteType_comp e.inv f)
  have : Algebra.FiniteType k R := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mp ‹LocallyOfFiniteType (structureMap k R)›)
  have : IsDomain R := (affine_isIntegral_iff (.of R)).mp (IsIntegral.of_isIso e.hom)
  have geom : GeometricallyIrreducible (structureMap k R) := by
    rw [eq]
    exact (MorphismProperty.cancel_left_of_respectsIso (P:=@GeometricallyIrreducible) e.inv f).mpr inferInstance
  have d : topologicalKrullDim X = ringKrullDim R := ((Scheme.homeoOfIso e).isHomeomorph.topologicalKrullDim_eq _).trans (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  let mark (a : closedPoints X) : closedPoints (Spec (.of R)) := ⟨e.hom a.val,by
    have image := (Scheme.homeoOfIso e).isClosedMap {a.val} a.property
    rwa [Set.image_singleton] at image⟩
  obtain ⟨K,_,_,_,Z,c,p,aff,var,geo,fin,fac,dZ,irr,z,t,hz,ht⟩ :=
    exists_markedMonodromySection k R geom (dim.trans_eq d) (mark x) (mark v) (g ≫ e.hom)
  let b := p ≫ e.inv
  have pb : IsPullback (pullback.fst p (g ≫ e.hom)) (pullback.snd p (g ≫ e.hom)) b g :=
    (IsPullback.of_hasPullback p (g ≫ e.hom)).of_iso (.refl _) (.refl _) (.refl _) e.symm
      (by simp) (by simp) (by simp [b]) (by simp)
  have : IrreducibleSpace (pullback b g : Scheme.{0}) :=
    (Scheme.homeoOfIso pb.isoPullback).irreducibleSpace_iff.mp irr
  let W := normalizationSchemeOverField K c
  let ν := normalizationOverField K c
  let a := pullback.fst b g
  have : Etale a := MorphismProperty.pullback_fst _ _ ‹Etale g›
  let hf := finite_irreducibleComponents_of_locallyOfFiniteType K c
  have : IsNormal W := Scheme.isNormal_normalizationScheme _ hf
  have : IsFinite ν := isFinite_normalizationOverField K c
  have sur : Surjective ν := Scheme.surjective_normalization _ hf
  have hvar := isVariety_normalizationOverField K c
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace (ν ≫ c)
  obtain ⟨z',hz'⟩ := exists_closedPoint_lift_in_range ν z (sur.1 z.val)
  obtain ⟨t',ht'⟩ := exists_closedPoint_lift_in_range ν t (sur.1 t.val)
  refine ⟨K,inferInstance,inferInstance,inferInstance,W,ν ≫ c,ν ≫ b,isAffine_of_isAffineHom ν,hvar,inferInstance,
    geometricallyIrreducible_normalization K c hf,inferInstance,?_,?_,
    irreducibleCover_comp ν b g (irreducibleCover_overNormalization a hf),z',t',?_,?_⟩
  · change (ν ≫ p ≫ e.inv) ≫ f = _
    rw [Category.assoc,Category.assoc,←eq,fac,Category.assoc]
  · rw [topologicalKrullDim_normalizationSchemeOverField K c,d]
    exact dZ
  · change e.inv (p (ν z'.val)) = _
    rw [hz',hz]
    exact (Scheme.homeoOfIso e).left_inv _
  · change e.inv (p (ν t'.val)) = _
    rw [ht',ht]
    exact (Scheme.homeoOfIso e).left_inv _

end DimensionGrowth
