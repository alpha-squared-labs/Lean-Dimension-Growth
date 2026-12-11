/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseGraphCompactification

/-! Finite compactification of the full order-q Artin–Schreier cover of an
affine phase in any dimension, by pulling back the projective generator map. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ParameterProjectiveLine
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k K A : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K] [NeZero (2 : K)]
  [Algebra k K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]

/-- The given polynomial phase, as a map to the full finite chart of the parameter line. -/
def fourierPhaseParameter {K A : Type} [Field K] [CommRing A] [Algebra K A] (r : A) :
    Spec (.of A) ⟶ parameterOpen (1 : K[X]) :=
  Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift (1 : K[X])
    (g := (aeval r : K[X] →ₐ[K] A).toRingHom) (by simp)))

/-- A model of the base and a finite extension of that model with the
prescribed full cover as its exact inverse image over the entire affine chart. -/
theorem fourierPhase_finiteCoverCompactificationOverLine (r : A) :
    ∃ (M : TauCeti.Compactification (Spec.algebraMap K A)) (W : Scheme.{0})
      (i : Spec (.of (Cover k r)) ⟶ W) (g : W ⟶ M.Xbar),
      IsOpenImmersion i ∧ IsFinite g ∧ IsPullback (Spec.algebraMap A (Cover k r)) i M.j g ∧
        ∃ b : M.Xbar ⟶ (parameterCompactification K 1).Xbar, IsProper b ∧
          M.j ≫ b = fourierPhaseParameter (K:=K) r ≫ (parameterCompactification K 1).j ∧
          b ≫ (parameterCompactification K 1).p = M.p := by
  let D : Polynomial K := 1
  have nz : D ≠ 0 := one_ne_zero
  let R := Localization.Away D
  let t := algebraMap (Polynomial K) R X
  let φ : R →+* A := IsLocalization.Away.lift D (g := (aeval r : Polynomial K →ₐ[K] A).toRingHom) (by simp [D])
  let := φ.toAlgebra
  have val : algebraMap R A t = r := by
    change φ (algebraMap (Polynomial K) R X) = r
    simp [φ,IsLocalization.Away.lift_eq]
  let a := Spec.map (CommRingCat.ofHom φ)
  let T := parameterCompactification K D
  have base : a ≫ parameterStructure D = Spec.algebraMap K A := by
    unfold parameterStructure parameterInclusion
    simp only [a,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun c ↦ by
      change φ (algebraMap (Polynomial K) R (C c)) = algebraMap K A c
      simp [φ,IsLocalization.Away.lift_eq])
  let b := generatorProjection K k D nz
  have : IsFinite b := generatorProjection_finite K k D nz
  let sq := AffineEtaleStalk.etaleChartBasePullback (coverBaseChart (k := k) t r val)
  let outer := sq.paste_horiz (generatorProjection_cartesian K k D nz).flip
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let L := (finiteTypeAffine_hasCompactification K A).some
  have over : (a ≫ T.j) ≫ T.p = Spec.algebraMap K A := by rw [Category.assoc,T.obj.ι_π]; exact base
  let G := compactifyPhaseGraph (Spec.algebraMap K A) L T.p (a ≫ T.j) over
  have total : G.j ≫ (G.p ≫ T.p) = Spec.algebraMap K A := by rw [← Category.assoc,G.obj.ι_π,over]
  let M := TauCeti.Compactification.ofHom G.j (G.p ≫ T.p) total
  change IsPullback _ (Spec.algebraMap A (Cover k r)) b (a ≫ T.j) at outer
  rw [← G.obj.ι_π] at outer
  obtain ⟨W,i,g,oi,fg,cart⟩ := finiteCover_overPhaseGraph G.j G.p b _ outer
  exact ⟨M,W,i,g,oi,fg,cart,G.p,inferInstance,G.obj.ι_π,rfl⟩

/-- Forgetting the phase projection recovers the absolute finite compactification. -/
theorem fourierPhase_finiteCoverCompactification (r : A) :
    ∃ (M : TauCeti.Compactification (Spec.algebraMap K A)) (W : Scheme.{0})
      (i : Spec (.of (Cover k r)) ⟶ W) (g : W ⟶ M.Xbar),
      IsOpenImmersion i ∧ IsFinite g ∧ IsPullback (Spec.algebraMap A (Cover k r)) i M.j g := by
  obtain ⟨M,W,i,g,oi,fg,cart,_⟩ := fourierPhase_finiteCoverCompactificationOverLine (k:=k) (K:=K) r
  exact ⟨M,W,i,g,oi,fg,cart⟩

end DimensionGrowth
