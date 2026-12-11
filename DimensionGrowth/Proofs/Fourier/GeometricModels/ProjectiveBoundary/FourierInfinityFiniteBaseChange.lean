/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedBaseChange
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityBaseChange
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityChartIso

/-! Ordinary derived base change on the finite compactification with
variable nonzero frequency (Katz–Laumon, Lemma 2.4.2). -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [CommRing A] [IsDomain A] (p e : ℕ) [Fact p.Prime] [CharP A p] (hq : 2 ≤ p^e) (ξ : A)
local notation "T" => InfinityVariableFiniteRing (p^e) ξ
local notation "C₁" => InfinityCoverRing (p^e) ξ
local notation "C₀" => InfinitySmoothRing (p^e) ξ
local notation "E" => infinityVariableChartIso p e hq ξ
local notation "j" => Spec.map (CommRingCat.ofHom (E).symm.toRingEquiv.toRingHom)
local notation "g₁" => (j) ≫ Spec.algebraMap (C₀) (C₁)
local notation "g₀" => Spec.algebraMap A (C₀)
include hq

private theorem variableProjection_comp : (g₁) ≫ (g₀) = Spec.algebraMap A (T) := by
  simp only [← Spec.map_comp]
  apply congrArg (fun f : A →+* (T) => Spec.map (CommRingCat.ofHom f))
  ext a
  exact ((E).symm.commutes a : _)

private theorem variableProjection_radicial : UniversalHomeomorphism (g₁) := by
  have : IsIso (j) := inferInstanceAs (IsIso (Scheme.Spec.mapIso (E).symm.toRingEquiv.toCommRingCatIso.op).hom)
  exact universalHomeomorphism_comp _ _ ((universalHomeomorphism_iff_integral_universallyInjective_surjective (j)).2
    ⟨inferInstance,inferInstance,inferInstance⟩) (infinityProjection_radicial ξ p e hq)

variable {U Y : Scheme.{0}} (Λ : Type) [CommRing Λ]
/-- For the finite compactified chart itself, in a single arbitrary Cartesian
square, the canonical base change map is invertible on every D⁺ complex
of modules killed by an integer invertible on the reciprocal base. -/
theorem infinityFiniteChart_baseChange (N : ℕ) (pos : 0 < N) (unit : IsUnit (N : A)) (van : (N : Λ) = 0)
    (f : U ⟶ Spec (.of A)) [QuasiCompact f] [QuasiSeparated f] (h : Y ⟶ Spec (.of (T))) (v : Y ⟶ U)
    (sq : IsPullback h v (Spec.algebraMap A (T)) f)
    (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ U)) :
    IsIso ((etaleModuleDerivedBaseChange.{0,0} Λ f h (Spec.algebraMap A (T)) v sq.w).app K) := by
  rw [← isIso_etaleModuleDerivedBaseChangeMatePlus_app_iff, ← isIso_smallEtaleDerivedBaseChangeAb_app_iff]
  have := infinityProjection_smooth (p^e) ξ
  have := variableProjection_radicial p e hq ξ
  have eq := variableProjection_comp p e hq ξ
  have sq' : IsPullback h v ((g₁) ≫ (g₀)) f := eq.symm ▸ sq
  have pass := smoothRadicial_baseChange_complex (g₀) (g₁) f h v sq'
    ((etaleModuleForgetAb.{0,0} Λ U).mapDerivedCategoryPlus.obj K) (fun i s a =>
      ⟨N,pos,by simpa only [map_natCast,Int.cast_natCast] using unit.map (Scheme.ΓSpecIso (.of A)).inv.hom,
        moduleCohomologyStalk_annihilator N van K i s a⟩)
  let K' := (etaleModuleForgetAb.{0,0} Λ U).mapDerivedCategoryPlus.obj K
  have transport (a b : Spec (.of (T)) ⟶ Spec (.of A)) (w : a = b) (ha : h ≫ a = v ≫ f) (hb : h ≫ b = v ≫ f) :
      IsIso ((smallEtaleDerivedBaseChangeAb a f h v ha).app K') →
        IsIso ((smallEtaleDerivedBaseChangeAb b f h v hb).app K') := by subst b; exact id
  exact transport _ _ eq sq'.w sq.w pass

/-- The same canonical comparison in the unbounded derived category, at a
complex with cohomology bounded below, as used by the Fourier kernel. -/
theorem infinityFiniteChart_unboundedBaseChange (N : ℕ) (pos : 0 < N) (unit : IsUnit (N : A)) (van : (N : Λ) = 0)
    (f : U ⟶ Spec (.of A)) [QuasiCompact f] [QuasiSeparated f] (h : Y ⟶ Spec (.of (T))) (v : Y ⟶ U)
    (sq : IsPullback h v (Spec.algebraMap A (T)) f)
    (K : DerivedCategory (EtaleModules.{0,0} Λ U)) (n : ℤ) (hn : K.IsGE n) :
    IsIso ((etaleModuleDerivedBaseChangeUnbounded.{0,0} Λ f (Spec.algebraMap A (T)) v h sq.w.symm).app K) :=
  isIso_unboundedBaseChange_of_plus Λ f _ v h sq.w.symm
    (infinityFiniteChart_baseChange p e hq ξ Λ N pos unit van f h v sq) K n hn

/-- The ambient base change used by horizontal pasting is invertible on the
variable finite chart at every bounded below complex. -/
theorem infinityFiniteChart_generalBaseChange (N : ℕ) (pos : 0 < N) (unit : IsUnit (N : A)) (van : (N : Λ) = 0)
    (f : U ⟶ Spec (.of A)) [QuasiCompact f] [QuasiSeparated f] (h : Y ⟶ Spec (.of (T))) (v : Y ⟶ U)
    (sq : IsPullback h v (Spec.algebraMap A (T)) f)
    (K : DerivedCategory (EtaleModules.{0,0} Λ U)) (n : ℤ) (hn : K.IsGE n) :
    IsIso ((etaleModuleDerivedBaseChangeGeneral.{0,0} Λ f (Spec.algebraMap A (T)) v h sq.w.symm).app K) :=
  isIso_generalBaseChange_of_plus Λ f _ v h sq.w.symm
    (infinityFiniteChart_baseChange p e hq ξ Λ N pos unit van f h v sq) K n hn

end DimensionGrowth.Fourier
