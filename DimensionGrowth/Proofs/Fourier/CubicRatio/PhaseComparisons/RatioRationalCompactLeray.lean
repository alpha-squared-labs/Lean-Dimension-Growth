/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioLerayPostnikov
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzPencilCompactLeray

/-! The antidiagonal of compact Leray with a uniform torsion allowance
before specializing the compact cohomology of the original source. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.RatioLeray
open EtaleCompactSections EtaleBaseChange EtaleLinearHom EndpointOrthogonality
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K R : Type} [Field K] [IsAlgClosed K] [CommRing R] {X Y : Scheme.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Spec (.of K)) (A : TauCeti.Compactification f)
    (D : TauCeti.Compactification g) (B : TauCeti.Compactification (f ≫ g))
    {J : Type} [SmallCategory J] (T : J ⥤ ModSheaf X R)
    (ann : ∀ a, ∃ t : ℕ, 0 < t ∧ t • 𝟙 (T.obj a) = 0)
local notation "H" j:arg n:arg => fourierCompactModuleFunctor j R n
local notation "inner" q:arg => chartCompactHigherImage A R q
include ann

/-- The same multiplier on the compact antidiagonal at every precision
annihilates the actual absolute compact groups to the power n+1. The
exponent of the original torsion coefficient may vary with the precision. -/
theorem compactDiagonal (n m : ℕ)
    (rows : ∀ a q, q ≤ n → ∀ x : (H D.j (n-q)).obj ((inner q).obj (T.obj a)), m • x = 0) :
    ∀ a, ∀ x : (H B.j n).obj (T.obj a), m^(n+1) • x = 0 := by
  obtain ⟨V,cmp⟩ := parameterGraphHigher f g A D B T ann properCurveBaseChange
  let N := absoluteParameterModel f g D V
  intro a
  let F := (extensionByZero V.j R).obj (T.obj a)
  let P := push V.p R
  let S := push D.p R
  let Φ := (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber (A := ModuleCat.{0} R)
  have := EtaleNearbyCycles.pullback_finiteLimits (R := R) V.p
  have : P.PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((etaleBaseChange V.p).sheafAdjunctionContinuous (ModuleCat.{0} R) _ _)
  have : Φ.Additive := Φ.additive_of_preserves_binary_products
  have total := composite P (S ⋙ Φ) F n m (fun q le ↦ by
    let d := n-q
    let step := S.rightDerived d ⋙ Φ
    let e := (compactModulePoint D R d).app ((inner q).obj (T.obj a)) ≪≫
      (step.mapIso ((cmp q).some.app a)).symm ≪≫ (exactPostcomp S Φ _ (Iso.refl _) d).app _
    exact annihilator_of_iso e m (rows a q le))
  let cp := Functor.rightDerivedIsoOfNatIso (thickeningPushComp R V.p D.p _ rfl) n
  let model := (compactModels_of_baseChange B N T ann (fun p _ ↦ properBaseChange_of_curves properCurveBaseChange p)
    (fun p _ ↦ properBaseChange_of_curves properCurveBaseChange p) n).some
  let e := ((exactPostcomp (P ⋙ S) Φ _ (Functor.associator P S Φ) n).app F).symm ≪≫
    Φ.mapIso (cp.app F) ≪≫ ((compactModulePoint N R n).app _).symm ≪≫ (model.app a).symm
  exact annihilator_of_iso e _ total

open scoped TensorProduct
/-- Inverting the common antidiagonal annihilator after the inverse
limit kills the specialized total group. -/
theorem compactDiagonal_specializes (n m : ℕ)
    (rows : ∀ a q, q ≤ n → ∀ x : (H D.j (n-q)).obj ((inner q).obj (T.obj a)), m • x = 0)
    {L : Type} [Field L] (χ : R →+* L) (invert : (m : L) ≠ 0) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} χ).obj (limit (T ⋙ H B.j n))) := by
  let := χ.toAlgebra
  let F := T ⋙ H B.j n
  have vanish := compactDiagonal f g A D B T ann n m rows
  have limitKill (x : ↥(limit F)) : m^(n+1) • x = 0 := by
    apply Concrete.limit_ext F
    intro a
    rw [map_nsmul,map_zero]
    exact vanish a _
  have divide (l : L) : m^(n+1) • (((m:L)^(n+1))⁻¹ * l) = l := by
    simp [nsmul_eq_mul,pow_ne_zero (n+1) invert]
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have zero (z : L ⊗[R] ↥(limit F)) : z = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul l x =>
      rw [←divide l,TensorProduct.smul_tmul,limitKill,TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha,hb,add_zero]
  exact ⟨fun x y ↦ (zero x).trans (zero y).symm⟩

omit ann in
/-- Over a curve, only the top compact group of the relative u-th row
and the relative higher rows need a uniform annihilator. Binary torsion
on the original coefficient may grow without bound along the tower. The bound
holds in every total degree beyond u+1. -/
theorem curveTop_specializes [NeZero (2 : K)] (dim : topologicalKrullDim D.Xbar ≤ 1)
    (binary : ∀ a, ∃ r : ℕ, (2^r : ℕ) • 𝟙 (T.obj a) = 0) (u d m : ℕ) (above : u+2 ≤ d)
    (higher : ∀ a q, u < q → q ≤ d → m • 𝟙 ((inner q).obj (T.obj a)) = 0)
    (top : ∀ a, ∀ x : (H D.j 2).obj ((inner u).obj (T.obj a)), m • x = 0)
    {L : Type} [Field L] (χ : R →+* L) (invert : (m : L) ≠ 0) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} χ).obj (limit (T ⋙ H B.j d))) := by
  have torsion (a : J) : ∃ t : ℕ, 0 < t ∧ t • 𝟙 (T.obj a) = 0 := by
    obtain ⟨r, hr⟩ := binary a
    exact ⟨2^r, pow_pos (by decide) _, hr⟩
  apply compactDiagonal_specializes f g A D B T torsion d m _ χ invert
  intro a q qd
  by_cases high : 2 < d-q
  · obtain ⟨r,hr⟩ := binary a
    let F := (inner q).obj (T.obj a)
    let E := (extensionByZero D.j R).obj F
    have : (extensionByZero A.j R).Additive := (extensionByZeroAdjunction A.j).left_adjoint_additive
    have : (extensionByZero D.j R).Additive := (extensionByZeroAdjunction D.j).left_adjoint_additive
    have kill := coefficientAnnihilator_map (extensionByZero D.j R)
      (coefficientAnnihilator_map ((push A.p R).rightDerived q) (coefficientAnnihilator_map (extensionByZero A.j R) hr))
    have : CompactSpace D.Xbar := QuasiCompact.compactSpace_of_compactSpace D.p
    have : IsNoetherian D.Xbar := { __ := LocallyOfFiniteType.isLocallyNoetherian D.p }
    have : QuasiSeparatedSpace D.Xbar := @IsLocallyNoetherian.quasiSeparatedSpace D.Xbar
      (LocallyOfFiniteType.isLocallyNoetherian D.p)
    have van : Subsingleton ((H D.j (d-q)).obj F) :=
      fourierModuleCohomology_zero_of_annihilator E (fourierSeparableCurve_binaryPowerBound D.p dim r) kill high
    exact fun _ ↦ @Subsingleton.elim ((H D.j (d-q)).obj F) van _ _
  by_cases hq : q = u
  · subst q
    rw [show d-u=2 by omega]
    exact top a
  · intro x
    have gt : u < q := by omega
    have kill := coefficientAnnihilator_map (H D.j (d-q)) (higher a q gt qd)
    simpa only [ModuleCat.hom_nsmul,LinearMap.smul_apply,ModuleCat.hom_id,LinearMap.id_apply,
      ModuleCat.hom_zero,LinearMap.zero_apply] using congrArg (fun h ↦ (ModuleCat.Hom.hom h) x) kill

end DimensionGrowth.RatioLeray
