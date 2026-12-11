/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierParameterStalkValuation
public import Mathlib.NumberTheory.RatFunc.Ostrowski
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-! The intrinsic normalized valuation at the missing point of the affine
chart equals the degree-at-infinity valuation in the same rational coordinate. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory IsDedekindDomain Polynomial
open scoped WithZero
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine FixedSquareEllipticOpen
open Stacks.AlgebraicGeometry.ProjPolyChart
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An algebraically closed constant field has trivial image in the
discrete value group, since each constant admits roots of every order. -/
private theorem constantTrivial {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (w : Valuation F ℤᵐ⁰) : w.IsTrivialOn K := by
  refine ⟨fun c nc ↦ ?_⟩
  let d := w.ord (algebraMap K F c)
  have zero : d = 0 := by
    by_contra h
    let n := d.natAbs + 1
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.succ_pos d.natAbs)
    have hd : (n : ℤ) ∣ d := by
      refine ⟨w.ord (algebraMap K F u),?_⟩
      dsimp [d]
      rw [←hu,map_pow,w.ord_pow]
    have bound := Int.natAbs_le_of_dvd_ne_zero hd h
    rw [Int.natAbs_natCast] at bound
    omega
  have ne := w.ne_zero_iff.mpr ((map_ne_zero (algebraMap K F)).mpr nc)
  have log : WithZero.log (w (algebraMap K F c)) = 0 := by simpa [d,Valuation.ord_def] using zero
  rw [← WithZero.exp_log ne,log,WithZero.exp_zero]

private theorem centre_unique {X : Scheme.{0}} [IsIntegral X] [X.IsSeparated] (x y : X)
    (hr : (algebraMap (X.presheaf.stalk x) X.functionField).range =
      (algebraMap (X.presheaf.stalk y) X.functionField).range) : x = y := by
  let e (z : X) := RingEquiv.ofBijective
    (algebraMap (X.presheaf.stalk z) X.functionField).rangeRestrict
    ⟨fun a b h ↦ IsFractionRing.injective _ _ (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩
  let g := ((e y).trans (RingEquiv.subringCongr hr.symm)).trans (e x).symm
  have hg (a : X.presheaf.stalk y) :
      algebraMap (X.presheaf.stalk x) X.functionField (g a) =
        algebraMap (X.presheaf.stalk y) X.functionField a := by
    change ((e x) (g a) : X.functionField) = _
    rw [show (e x) (g a) = RingEquiv.subringCongr hr.symm ((e y) a) from (e x).apply_symm_apply _]
    rfl
  let ι := Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField))
  have : IsDominant ι := ⟨RingHom.denseRange_comap_of_injective _
    (IsFractionRing.injective (X.presheaf.stalk x) X.functionField)⟩
  have H (z : X) : Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk z) X.functionField)) ≫
      X.fromSpecStalk z = X.fromSpecStalk (genericPoint X) :=
    X.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes (Set.mem_univ z))
  have eq : X.fromSpecStalk x = Spec.map (CommRingCat.ofHom g.toRingHom) ≫ X.fromSpecStalk y := by
    apply ext_of_isDominant ι
    have r : CommRingCat.ofHom g.toRingHom ≫
        CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField) =
        CommRingCat.ofHom (algebraMap (X.presheaf.stalk y) X.functionField) := by ext a; exact hg a
    rw [← Category.assoc,show ι ≫ Spec.map (CommRingCat.ofHom g.toRingHom) = _ from
      (Spec.map_comp ..).symm.trans (congrArg Spec.map r), H x, H y]
  have h := congrArg (fun f : Spec (X.presheaf.stalk x) ⟶ X ↦
    f (IsLocalRing.closedPoint (X.presheaf.stalk x))) eq
  have loc : IsLocalHom g.toRingHom := ⟨fun a ha ↦ by simpa using ha.map g.symm.toRingHom⟩
  have cp := @Spec_closedPoint (X.presheaf.stalk y) (X.presheaf.stalk x) _ _
    (CommRingCat.ofHom g.toRingHom) loc
  exact Scheme.fromSpecStalk_closedPoint.symm.trans (h.trans
    ((congrArg (X.fromSpecStalk y) cp).trans Scheme.fromSpecStalk_closedPoint))

open scoped Classical
variable (K : Type) [Field K] [IsAlgClosed K]
local notation "A" => CommRingCat.of K[X]
local notation "Y" => binaryProjectiveLine K
local notation "i" => parameterLineChart K
local instance : IsIntegral (Y) := lineIntegral K
local instance : IsDomain (A) := inferInstanceAs (IsDomain K[X])
local instance : IsDominant (i) := Stacks.Chow.isDominant_of_isOpenImmersion _
local notation "E" => IsLocalization.algEquiv (nonZeroDivisors (A)) (Spec (A)).functionField (RatFunc K)
local notation "T" => ((asIso (i).functionFieldMap).commRingCatIsoToRingEquiv.trans (E).toRingEquiv)

/-- At infinity the transported discrete valuation cannot be associated to
an affine prime, since the separated projective line gives each DVR a unique centre. -/
theorem parameterInfinity_normalizedValuation
    [IsDiscreteValuationRing ((Y).presheaf.stalk (parameterInfinity K))] :
    (IsDiscreteValuationRing.maximalIdeal ((Y).presheaf.stalk (parameterInfinity K))).valuation
      (Y).functionField = (RatFunc.inftyValuation K).comap (T).toRingHom := by
  classical
  let x := parameterInfinity K
  let v := (IsDiscreteValuationRing.maximalIdeal ((Y).presheaf.stalk x)).valuation (Y).functionField
  let w := v.comap (T).symm.toRingHom
  have sv : Function.Surjective v := (IsDiscreteValuationRing.maximalIdeal _).valuation_surjective _
  have sw : Function.Surjective w := sv.comp (T).symm.surjective
  have : w.IsTrivialOn K := constantTrivial w
  have : w.IsNontrivial := Valuation.isNontrivial_of_surjective sw
  have inf : w.IsEquiv (RatFunc.inftyValuation K) := by
    by_contra notInf
    obtain ⟨q,hq,_⟩ := RatFunc.valuation_isEquiv_adic_of_not_isEquiv_infty notInf
    let t : Spec (A) := ⟨q.asIdeal,q.isPrime⟩
    let vy := projToSpecCoeff K 1
    have : IsProper vy := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff K 1
    have : (Y).IsSeparated := by
      constructor
      rw [← Limits.terminal.comp_from vy]
      infer_instance
    have same : x = (i) t := by
      apply centre_unique
      ext z
      change (∃ a, algebraMap ((Y).presheaf.stalk x) (Y).functionField a = z) ↔
        ∃ a, algebraMap ((Y).presheaf.stalk ((i) t)) (Y).functionField a = z
      rw [parameterChart_stalk_integral_iff K q t rfl z]
      have weq : w ((T) z) = v z := by change v ((T).symm ((T) z)) = _; rw [(T).symm_apply_apply]
      have cmp : w ((T) z) ≤ 1 ↔ q.valuation (RatFunc K) ((T) z) ≤ 1 :=
        Valuation.isEquiv_iff_val_le_one.mp hq
      rw [←cmp,weq]
      exact ⟨fun ⟨a,ha⟩ ↦ ha ▸ HeightOneSpectrum.valuation_le_one _ a,
        IsDiscreteValuationRing.exists_lift_of_le_one⟩
    exact ((notMem_parameterLineChart_iff K x).mpr rfl) ⟨t,same.symm⟩
  have eq := Valuation.eq_of_isEquiv_of_surjective sw
    (KloostermanPolynomialCover.infinity_surjective (k:=K)) inf
  ext z
  have h := DFunLike.congr_fun eq ((T) z)
  change v ((T).symm ((T) z)) = _ at h
  rwa [(T).symm_apply_apply] at h

end DimensionGrowth.Fourier
