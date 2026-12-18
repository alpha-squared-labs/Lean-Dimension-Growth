/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotientSaturation
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import Mathlib.Algebra.CharP.Algebra

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SectionSurfacePoints
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.FlagFieldsOfDefinition
import Mathlib.Tactic

/-! Exact endpoint. Adapted from GeometricPositiveFlagQuotient. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpSeven


variable {K : Type} [Field K] {n r u : ℕ}

def off (F : Poly (Alg K) n) (V : Submodule (Alg K) (Vec (Alg K) n)) (u : ℕ)
    (x : Vec K n) : Prop :=
  let y := extendVec (algebraMap K (Alg K)) x
  eval y F = 0 ∧ ∀ W ∈ sectionLinearComponents F V u, y ∉ W

def cone (K : Type) [Field K] {r : ℕ} (u : ℕ) (G : Poly (Alg K) r) :=
  {y : Vec K r | y ≠ 0 → off G ⊤ u y}

theorem off_smul {F : Poly (Alg K) n} (hom : F.IsHomogeneous 3)
    {V : Submodule (Alg K) (Vec (Alg K) n)} {x : Vec K n} (hx : off F V u x)
    {s : K} (hs : s ≠ 0) : off F V u (s • x) := by
  let ι := algebraMap K (Alg K)
  have sm : extendVec ι (s • x) = ι s • extendVec ι x := by
    funext i; exact map_mul ι _ _
  unfold off at *
  dsimp only at *
  rw [sm,hom.eval_smul,hx.1,mul_zero]
  exact ⟨rfl,fun W hw h ↦ hx.2 W hw ((W.smul_mem_iff ((map_ne_zero ι).mpr hs)).mp h)⟩

theorem off_point {G : Poly (Alg K) r} (hom : G.IsHomogeneous 3) {y : Vec K r}
    (offy : off G ⊤ u y) (ny : y ≠ 0) :
    Projectivization.mk K y ny ∈ sectionOffLinearComponents K G ⊤ u := by
  let p := Projectivization.mk K y ny
  obtain ⟨a,eq⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp p.mk_rep
  have nz : a ≠ 0 := by intro h; rw [h,zero_smul] at eq; exact p.rep_ne_zero eq.symm
  have ho : off G ⊤ u p.rep := eq ▸ off_smul hom offy nz
  exact ⟨Submodule.mem_top,ho⟩

def liftMap (L : Vec K r →ₗ[K] Vec K n) := (L.toMatrix'.map (algebraMap K (Alg K))).mulVecLin

theorem extendRange {L : Vec K r →ₗ[K] Vec K n} {U : Submodule K (Vec K n)}
    (range : L.range = U) (rk : finrank K U = r) :
    (liftMap L).range = baseSpace U ∧ Function.Injective (liftMap L) := by
  have incl : baseSpace U ≤ (liftMap L).range := by
    rw [← range]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,geometricQuotient_extendVec L x⟩
  have dim := (liftMap L).finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at dim
  have same := Submodule.eq_of_le_of_finrank_le incl (by rw [baseSpace_finrank,rk]; exact (Nat.le_add_right _ _).trans_eq dim)
  refine ⟨same.symm,LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp ?_)⟩
  rw [← same,baseSpace_finrank,rk] at dim
  omega

theorem off_pullback {F : Poly (Alg K) n} {L : Vec K r →ₗ[K] Vec K n}
    {U : Submodule K (Vec K n)} (range : L.range = U) (rk : finrank K U = r)
    {x : Vec K r} (hx : off F (baseSpace U) u (L x)) :
    off (linearPullback (liftMap L) F) ⊤ u x := by
  obtain ⟨im,inj⟩ := extendRange range rk
  let ι := algebraMap K (Alg K)
  have eq : liftMap L (extendVec ι x) = extendVec ι (L x) := geometricQuotient_extendVec L x
  refine ⟨(eval_linearPullback ..).trans (eq.symm ▸ hx.1),?_⟩
  intro W hw mem
  apply hx.2 (W.map (liftMap L))
  · refine ⟨(Submodule.equivMapOfInjective _ inj W).finrank_eq.symm.trans hw.1,?_,?_⟩
    · rintro _ ⟨w,_,rfl⟩
      rw [← im]; exact (liftMap L).mem_range_self w
    · rintro _ ⟨w,hw',rfl⟩
      exact (eval_linearPullback ..).symm.trans (hw.2.2 w hw')
  · exact ⟨_,mem,eq⟩

theorem off_equiv {F : Poly (Alg K) r} (e : Vec K r ≃ₗ[K] Vec K r) {x : Vec K r}
    (h : x ∈ cone K u F) (nx : e x ≠ 0) :
    off (linearPullback (liftMap e.symm.toLinearMap) F) ⊤ u (e x) := by
  have rk : finrank K (⊤ : Submodule K (Vec K r)) = r := by rw [finrank_top,finrank_fin_fun]
  apply off_pullback (LinearMap.range_eq_top.mpr e.symm.surjective) rk
  have top : baseSpace (⊤ : Submodule K (Vec K r)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [baseSpace_finrank,rk,finrank_fin_fun])
  rw [top,LinearEquiv.coe_toLinearMap,e.symm_apply_apply]
  exact h (e.map_ne_zero_iff.mp nx)

end DimensionGrowth.SharpSeven
