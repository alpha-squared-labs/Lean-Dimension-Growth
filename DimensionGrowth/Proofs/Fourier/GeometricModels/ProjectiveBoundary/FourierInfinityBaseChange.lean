/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityChartPoints
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleModuleMatePlusProperBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.Unconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.BasePasting
import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientTensor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleCoefficientsAbelian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.BaseChangeOverField
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.UniversalHomeomorphismLegs
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.ConnectingMapCompatibility
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowNatTransDevissage

/-! Derived smooth base change composed with topological invariance,
as on the nonzero-frequency chart in Katz–Laumon §2.4. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedIndexing.commShiftRightDerivedFunctorPlus
  Stacks.DerivedIndexing.isTriangulated_rightDerivedFunctorPlus
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S U X Y : Scheme.{0}}
local notation "AbD" T:arg => DerivedCategory.Plus (Sheaf (Scheme.smallEtaleTopology T) Ab.{1})
local notation "H" i => DerivedCategory.Plus.homologyFunctor _ i

/-- Smooth base change for a bounded-below complex with prime-to-residue-characteristic
torsion stalks. The cohomological amplitude can be unbounded above. -/
theorem smoothBaseChange_complex (g : X ⟶ S) (f : U ⟶ S) (h : Y ⟶ X) (e : Y ⟶ U)
    (sq : IsPullback h e g f) [Smooth g] [QuasiCompact f] [QuasiSeparated f]
    (K : AbD U) (tors : ∀ (i : ℤ) (s : GeometricPoint U) (a : (smallEtaleStalkAb s.hom).obj ((H i).obj K)),
      ∃ n : ℕ, 0 < n ∧ IsUnit ((n : ℤ) : Γ(S, ⊤)) ∧ n • a = 0) :
    IsIso ((smallEtaleDerivedBaseChangeAb g f h e sq.w).app K) := by
  have := commShift_smallEtaleDerivedBaseChangeAb g f h e sq.w
  obtain ⟨l,lo⟩ := K.property
  have : K.IsGE l := (DerivedCategory.Plus.isGE_ι_obj_iff K l).mp lo
  refine DerivedCategory.Plus.isIso_app_of_isGE_of_isIso_app_single
    (smallEtaleDerivedBaseChangeAb g f h e sq.w) ?_ ?_ K l inferInstance fun n => ?_
  · intro M i hi
    have := hi
    have := (smallEtalePushforwardAb f).isGE_rightDerivedFunctorPlus_obj M i
    exact (smallEtalePullbackAb g).isGE_rightDerivedFunctorPlus_obj _ i
  · intro M i hi
    have := hi
    have := (smallEtalePullbackAb e).isGE_rightDerivedFunctorPlus_obj M i
    exact (smallEtalePushforwardAb h).isGE_rightDerivedFunctorPlus_obj _ i
  · exact (BaseChangeOverField.isIso_smallEtaleDerivedBaseChangeAb_app_single_iff g f h e sq.w _).2
      (SmoothBaseChange.isIso_higherBaseChangeMapAb_app_of_smooth g h e f sq _ (tors n))

/-- Smooth base change followed by topological invariance, for any pullback square
over the composite. -/
theorem smoothRadicial_baseChange_complex {X₀ X₁ : Scheme.{0}} (g₀ : X₀ ⟶ S) (g₁ : X₁ ⟶ X₀)
    [Smooth g₀] [UniversalHomeomorphism g₁] (f : U ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (h : Y ⟶ X₁) (v : Y ⟶ U) (sq : IsPullback h v (g₁ ≫ g₀) f)
    (K : AbD U) (tors : ∀ (i : ℤ) (s : GeometricPoint U) (a : (smallEtaleStalkAb s.hom).obj ((H i).obj K)),
      ∃ n : ℕ, 0 < n ∧ IsUnit ((n : ℤ) : Γ(S, ⊤)) ∧ n • a = 0) :
    IsIso ((smallEtaleDerivedBaseChangeAb (g₁ ≫ g₀) f h v sq.w).app K) := by
  let sq₀ := IsPullback.of_hasPullback g₀ f
  let e₁ := sq₀.lift (h ≫ g₁) v (by rw [Category.assoc,sq.w])
  have sq₁ := IsPullback.of_bot' sq sq₀
  have : UniversalHomeomorphism e₁ := Stacks.Etale.universalHomeomorphism_of_isPullback sq₁.flip
  have := isIso_smallEtaleDerivedBaseChangeAb_of_universalHomeomorphism g₁ _ h e₁ sq₁.w
  have pass := isIso_smallEtaleDerivedBaseChangeAb_comp_app g₀ g₁ f _ _ h e₁ sq₀.w sq₁.w
    (sq₁.paste_vert sq₀).w K (smoothBaseChange_complex g₀ f _ _ sq₀ K tors) inferInstance
  have w : e₁ ≫ pullback.snd g₀ f = v := sq₀.lift_snd ..
  have transport (a b : Y ⟶ U) (eq : a = b) (ha : h ≫ (g₁ ≫ g₀) = a ≫ f)
      (hb : h ≫ (g₁ ≫ g₀) = b ≫ f) :
      IsIso ((smallEtaleDerivedBaseChangeAb (g₁ ≫ g₀) f h a ha).app K) →
        IsIso ((smallEtaleDerivedBaseChangeAb (g₁ ≫ g₀) f h b hb).app K) := by subst b; exact id
  exact transport _ _ w _ sq.w pass

variable {A : Type} [CommRing A] [IsDomain A] (p e : ℕ) [Fact p.Prime] [CharP A p]
    (hq : 2 ≤ p^e) (ξ : A)
local notation "C₀" => InfinitySmoothRing (p^e) ξ
local notation "C₁" => InfinityCoverRing (p^e) ξ
local notation "g₀" => Spec.algebraMap A (C₀)
local notation "g₁" => Spec.algebraMap (C₀) (C₁)
include hq

/-- The compactified Artin–Schreier chart commutes with ordinary derived
direct image under base change, in particular with Rj_* for a quasi-compact
open immersion j into the reciprocal coordinate line. -/
theorem infinityChart_baseChange (f : U ⟶ Spec (.of A)) [QuasiCompact f] [QuasiSeparated f]
    {Y₀ Y₁ : Scheme.{0}} (h₀ : Y₀ ⟶ Spec (.of (C₀))) (e₀ : Y₀ ⟶ U)
    (h₁ : Y₁ ⟶ Spec (.of (C₁))) (e₁ : Y₁ ⟶ Y₀)
    (sq₀ : IsPullback h₀ e₀ (g₀) f) (sq₁ : IsPullback h₁ e₁ (g₁) h₀)
    (K : AbD U) (tors : ∀ (i : ℤ) (s : GeometricPoint U) (a : (smallEtaleStalkAb s.hom).obj ((H i).obj K)),
      ∃ n : ℕ, 0 < n ∧ IsUnit ((n : ℤ) : Γ(Spec (.of A), ⊤)) ∧ n • a = 0) :
    IsIso ((smallEtaleDerivedBaseChangeAb ((g₁) ≫ (g₀)) f h₁ (e₁ ≫ e₀) (sq₁.paste_vert sq₀).w).app K) := by
  have := infinityProjection_smooth (p^e) ξ
  have := infinityProjection_radicial ξ p e hq
  exact smoothRadicial_baseChange_complex (g₀) (g₁) f h₁ (e₁ ≫ e₀) (sq₁.paste_vert sq₀) K tors

variable (Λ : Type) [CommRing Λ]

/-- The same canonical comparison on the actual module complexes used for the
Fourier integral. An annihilator invertible on the base may be chosen for each
element of each geometric cohomology stalk. -/
theorem infinityChart_moduleBaseChange (f : U ⟶ Spec (.of A)) [QuasiCompact f] [QuasiSeparated f]
    {Y₀ Y₁ : Scheme.{0}} (h₀ : Y₀ ⟶ Spec (.of (C₀))) (e₀ : Y₀ ⟶ U)
    (h₁ : Y₁ ⟶ Spec (.of (C₁))) (e₁ : Y₁ ⟶ Y₀)
    (sq₀ : IsPullback h₀ e₀ (g₀) f) (sq₁ : IsPullback h₁ e₁ (g₁) h₀)
    (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ U))
    (tors : ∀ (i : ℤ) (s : GeometricPoint U)
      (a : (smallEtaleStalkAb s.hom).obj ((H i).obj ((etaleModuleForgetAb.{0,0} Λ U).mapDerivedCategoryPlus.obj K))),
      ∃ n : ℕ, 0 < n ∧ IsUnit ((n : ℤ) : Γ(Spec (.of A), ⊤)) ∧ n • a = 0) :
    IsIso ((etaleModuleDerivedBaseChange.{0,0} Λ f h₁ ((g₁) ≫ (g₀)) (e₁ ≫ e₀) (sq₁.paste_vert sq₀).w).app K) := by
  rw [← isIso_etaleModuleDerivedBaseChangeMatePlus_app_iff, ← isIso_smallEtaleDerivedBaseChangeAb_app_iff]
  exact infinityChart_baseChange p e hq ξ f h₀ e₀ h₁ e₁ sq₀ sq₁ _ tors

omit hq in
/-- An annihilator of the coefficient ring kills each ordinary geometric
cohomology stalk of every bounded-below module complex. -/
theorem moduleCohomologyStalk_annihilator {Λ : Type} [CommRing Λ] (N : ℕ) (van : (N : Λ) = 0)
    (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ U)) (i : ℤ) (s : GeometricPoint U)
    (a : (smallEtaleStalkAb s.hom).obj ((H i).obj ((etaleModuleForgetAb.{0,0} Λ U).mapDerivedCategoryPlus.obj K))) :
    N • a = 0 := by
  let F := etaleModuleForgetAb.{0,0} Λ U
  let E := (H i).obj K
  let t := smallEtaleStalkAb s.hom
  have zero := EtaleCoefficients.nsmul_id_map_eq_zero N (F ⋙ t) (coefficientMultiple_zero U N van E)
  let cmp := t.mapIso ((Stacks.Homology.derivedHomologyIso F i).app K.obj)
  have hz := EtaleCoefficients.nsmul_id_eq_zero_of_iso N cmp.symm zero
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hz) a

/-- An annihilator for the coefficient ring that is invertible in A suffices
for all bounded-below complexes of modules, without a constructibility hypothesis. -/
theorem infinityChart_baseChange_of_annihilator (N : ℕ) (pos : 0 < N) (unit : IsUnit (N : A))
    (van : (N : Λ) = 0) (f : U ⟶ Spec (.of A)) [QuasiCompact f] [QuasiSeparated f]
    {Y₀ Y₁ : Scheme.{0}} (h₀ : Y₀ ⟶ Spec (.of (C₀))) (e₀ : Y₀ ⟶ U)
    (h₁ : Y₁ ⟶ Spec (.of (C₁))) (e₁ : Y₁ ⟶ Y₀)
    (sq₀ : IsPullback h₀ e₀ (g₀) f) (sq₁ : IsPullback h₁ e₁ (g₁) h₀)
    (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ U)) :
    IsIso ((etaleModuleDerivedBaseChange.{0,0} Λ f h₁ ((g₁) ≫ (g₀)) (e₁ ≫ e₀) (sq₁.paste_vert sq₀).w).app K) := by
  apply infinityChart_moduleBaseChange p e hq ξ Λ f h₀ e₀ h₁ e₁ sq₀ sq₁ K
  intro i s a
  refine ⟨N,pos,?_,?_⟩
  · simpa only [map_natCast, Int.cast_natCast] using unit.map (Scheme.ΓSpecIso (.of A)).inv.hom
  · exact moduleCohomologyStalk_annihilator N van K i s a

end DimensionGrowth.Fourier
