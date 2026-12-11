/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerSignSheaf
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseGraphCompactification
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.RatFunc.Degree

/-! Compactify the unit function by its graph over the projective line.
Over the multiplicative group the universal quadratic cover is integral
and finite étale. Its finite normalization over the projective line
pulls back to a finite compactification of the given square-root cover. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Limits Polynomial
open scoped TensorProduct
namespace DimensionGrowth.KummerSign
open EtaleCompactSections ParameterProjectiveLine EllipticHalving
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

def coverBaseChange (u : A) (v : B) (eq : algebraMap A B u = v) :
    B ⊗[A] Cover u ≃ₐ[B] Cover v := by
  let right := Algebra.TensorProduct.rid A B B
  apply adjoinChartEquiv right (equation u) (equation v)
  have base : baseChartRingMap right = algebraMap A B :=
    RingHom.ext fun a ↦ baseChartRingMap_algebraMap right a
  simp [base,equation,eq]

variable (K : Type) [Field K]
local notation "D" => (X : K[X])
local notation "L" => Localization.Away (D)
local notation "t" => algebraMap (Polynomial K) (L) X

theorem universalChart_integral : IsDomain (Cover t) := by
  let φ := algebraMap K[X] (RatFunc K)
  have unit : IsUnit (φ X) := by
    change IsUnit (algebraMap K[X] (RatFunc K) X)
    rw [RatFunc.algebraMap_X]
    exact RatFunc.X_ne_zero.isUnit
  let h := IsLocalization.Away.lift (S := L) D unit
  have : IsDomain (L) := Localization.Away.isDomain (X_ne_zero (R := K))
  let := h.toAlgebra
  have : IsScalarTower K[X] (L) (RatFunc K) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (IsLocalization.Away.lift_eq D unit a).symm
  have : IsFractionRing (L) (RatFunc K) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (.powers D) (L) (RatFunc K)
  have inj : Function.Injective h := IsFractionRing.injective (L) (RatFunc K)
  have ht : h t = RatFunc.X := (IsLocalization.Away.lift_eq D unit X).trans RatFunc.algebraMap_X
  have prime : Prime ((equation t).map h) := by
    rw [equation,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,ht]
    apply Irreducible.prime
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
    intro y eq
    have nz : y ≠ 0 := fun h ↦ RatFunc.X_ne_zero (by simpa [h] using eq.symm)
    have deg := congrArg RatFunc.intDegree eq
    rw [pow_two,RatFunc.intDegree_mul nz nz,RatFunc.intDegree_X] at deg
    omega
  have mon : (equation t).Monic := monic_X_pow_sub_C _ (by decide)
  apply AdjoinRoot.isDomain_of_prime
  refine ⟨mon.ne_zero,fun v ↦ prime.not_isUnit (v.map (Polynomial.mapRingHom h)),?_⟩
  intro a b hab
  have mapped := (Polynomial.map_dvd_map h inj mon).mpr hab
  rw [Polynomial.map_mul] at mapped
  exact (prime.dvd_or_dvd mapped).imp (Polynomial.map_dvd_map h inj mon).mp (Polynomial.map_dvd_map h inj mon).mp

variable [NeZero (2:K)] [Algebra K A] [Algebra.FiniteType K A]

/-- A finite map on a proper compactification whose inverse image on the
whole affine chart is the original quadratic cover. A may be reducible. -/
theorem finiteCompactification (u : A) (hu : IsUnit u) :
    ∃ (M : TauCeti.Compactification (Spec.algebraMap K A)) (Y : Scheme.{0})
      (v : Spec (CommRingCat.of (Cover u)) ⟶ Y) (g : Y ⟶ M.Xbar),
      IsOpenImmersion v ∧ IsFinite g ∧ IsPullback (Spec.algebraMap A (Cover u)) v M.j g := by
  have : IsDomain (L) := Localization.Away.isDomain (X_ne_zero (R := K))
  let h := Spec.algebraMap (L) (Cover t)
  have unit : IsUnit (t) := IsLocalization.Away.algebraMap_isUnit D
  obtain ⟨et,⟨basis⟩⟩ := cover_finiteEtale (t) unit
    (by simpa only [map_ofNat] using (NeZero.ne (2:K)).isUnit.map (algebraMap K (L)))
  have : Module.Finite (L) (Cover t) := Module.Finite.of_basis basis
  have : IsFinite h := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Etale h := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr et)
  let := universalChart_integral K
  let T := parameterCompactification K D
  let b := (h ≫ T.j).fromNormalization
  have : IsFinite b := parameterCover_normalization_finite K D h
  let a := (aeval u : K[X] →ₐ[K] A).toRingHom
  have au : IsUnit (a X) := by simpa only [a,AlgHom.toRingHom_eq_coe, RingHom.coe_coe,aeval_X] using hu
  let φ := IsLocalization.Away.lift (S := L) D au
  let := φ.toAlgebra
  have val : algebraMap (L) A t = u := (IsLocalization.Away.lift_eq D au X).trans (aeval_X u)
  let f := Spec.map (CommRingCat.ofHom φ)
  have base : f ≫ parameterStructure D = Spec.algebraMap K A := by
    unfold parameterStructure parameterInclusion
    simp only [f,←Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun c ↦ by
      change φ (algebraMap K[X] (L) (C c)) = algebraMap K A c
      simp [φ,IsLocalization.Away.lift_eq,a])
  have cart := (AffineEtaleStalk.etaleChartBasePullback (coverBaseChange t u val)).paste_horiz
    (finiteCoverNormalization_isPullback h T.j)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let M := (finiteTypeAffine_hasCompactification K A).some
  let G := compactifyPhaseGraph (Spec.algebraMap K A) M T.p (f ≫ T.j) (by rw [Category.assoc,T.obj.ι_π,base])
  change IsPullback _ (Spec.algebraMap A (Cover u)) b (f ≫ T.j) at cart
  rw [← G.obj.ι_π] at cart
  obtain ⟨Y,v,g,oi,fin,sq⟩ := finiteCover_overPhaseGraph G.j G.p b _ cart
  exact ⟨TauCeti.Compactification.ofHom G.j (G.p ≫ T.p)
    (by rw [←Category.assoc,G.obj.ι_π,Category.assoc,T.obj.ι_π,base]),Y,v,g,oi,fin,sq⟩

end DimensionGrowth.KummerSign
