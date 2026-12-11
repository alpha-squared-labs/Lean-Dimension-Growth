/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule
public import StacksFrontier.Algebra.Homology.DerivedCategory.PlusTwoDegreeHomVanishing
import StacksFrontier.Topology.Sheaves.Cohomology.Vanishing.NoetherianSpaces

/-! Orthogonality in an ordinary cohomology window from the Ext groups of the
source and target cohomology sheaves. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (Λ : Type) [CommRing Λ] {X : Scheme.{0}}
local notation "A₀" => EtaleModules.{0,0} Λ X
local notation "D₀" => DerivedCategory.Plus (A₀)
local notation "t₀" => DerivedCategory.Plus.TStructure.t (C := (A₀))
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i
local notation "S" i:arg => DerivedCategory.Plus.singleFunctor (A₀) i

private def windowTopIso (K : D₀) (m : ℤ) (le : K.IsLE m) :
    ((t₀).truncGE m).obj K ≅ (S m).obj ((H m).obj K) := by
  let R := ((t₀).truncGE m).obj K
  have : R.IsGE m := inferInstanceAs ((t₀).IsGE (((t₀).truncGE m).obj K) m)
  have : R.IsLE m := inferInstanceAs ((t₀).IsLE (((t₀).truncGE m).obj K) m)
  have single := DerivedCategory.Plus.exists_iso_singleFunctor_obj_of_isGE_of_isLE R m
  let M := single.choose
  let e := single.choose_spec.some
  have := DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app m m le_rfl K
  let cmp := asIso ((H m).map (((t₀).truncGEπ m).app K)) ≪≫ (H m).mapIso e ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := (A₀)) m).app M
  exact e ≪≫ (S m).mapIso cmp.symm

private def windowLowerHomologyIso (K : D₀) (m i : ℤ) (lt : i < m) :
    (H i).obj (((t₀).truncLT m).obj K) ≅ (H i).obj K := by
  have := DerivedCategory.Plus.isIso_homologyMap_truncLTι_app m i lt K
  exact asIso ((H i).map (((t₀).truncLTι m).app K))

/-- For a target in degree j the part of the source below j is automatically
orthogonal. Peeling off one top degree at a time accounts for the rest. -/
private theorem window_to_single (j : ℤ) (M : A₀) (n : ℕ) (m : ℤ) (K : D₀)
    (len : m < j + n) (le : K.IsLE m)
    (ext : ∀ i : ℤ, j ≤ i → i ≤ m → Subsingleton (Abelian.Ext.{1} ((H i).obj K) M (i-j).toNat))
    (f : K ⟶ (S j).obj M) : f = 0 := by
  induction n generalizing m K with
  | zero =>
    exact (t₀).zero_of_isLE_of_isGE f m j (by omega) le inferInstance
  | succ n ih =>
    by_cases hm : j ≤ m
    · let T := ((t₀).triangleLTGE m).obj K
      have d := (t₀).triangleLTGE_distinguished m K
      have zl : T.mor₁ ≫ f = 0 := by
        apply ih (m-1) T.obj₁ (by omega) ((t₀).isLE_truncLT_obj K m (m-1) (by omega))
        intro i hi hi'
        exact Stacks.CohomologyVanishing.subsingleton_ext_of_iso_source
          (windowLowerHomologyIso Λ K m i (by omega)).symm _ (ext i hi (by omega))
      obtain ⟨g,hg⟩ := Triangle.yoneda_exact₂ T d f zl
      let e := windowTopIso Λ K m le
      have zg : g = 0 := by
        apply (cancel_epi e.inv).mp
        rw [comp_zero]
        exact Stacks.DerivedCategoryPlus.singleFunctor_hom_eq_zero_of_subsingleton_ext
          _ _ m j (m-j).toNat (by omega) (ext m hm le_rfl) _
      rw [hg,zg,comp_zero]
    · exact (t₀).zero_of_isLE_of_isGE f m j (by omega) le inferInstance

/-- Filter the bounded target by its ordinary cohomology. For each top
quotient the source calculation needs only the degrees weakly above it. -/
private theorem window_to_bounded (K : D₀) (leK : K.IsLE 0) (a : ℤ)
    (n : ℕ) (b : ℤ) (N : D₀) (len : b < a + n) (ge : N.IsGE a) (le : N.IsLE b)
    (ext : ∀ i j : ℤ, a ≤ j → j ≤ b → j ≤ i → i ≤ 0 →
      Subsingleton (Abelian.Ext.{1} ((H i).obj K) ((H j).obj N) (i-j).toNat))
    (f : K ⟶ N) : f = 0 := by
  induction n generalizing b N with
  | zero =>
    exact ((t₀).isZero N b a (by omega)).eq_of_tgt _ _
  | succ n ih =>
    by_cases hb : a ≤ b
    · let T := ((t₀).triangleLTGE b).obj N
      have d := (t₀).triangleLTGE_distinguished b N
      let e := windowTopIso Λ N b le
      have zr : f ≫ T.mor₂ = 0 := by
        apply (cancel_mono e.hom).mp
        rw [zero_comp]
        exact window_to_single Λ b ((H b).obj N) ((-b).toNat+1) 0 K (by omega) leK
          (fun i hi hi' ↦ ext i b hb le_rfl hi hi') _
      obtain ⟨g,hg⟩ := Triangle.coyoneda_exact₂ T d f zr
      have zl : g = 0 := by
        apply ih (b-1) T.obj₁ (by omega) (inferInstanceAs ((t₀).IsGE (((t₀).truncLT b).obj N) a))
          ((t₀).isLE_truncLT_obj N b (b-1) (by omega))
        intro i j hj hj' hi hi'
        exact Stacks.CohomologyVanishing.subsingleton_ext_of_iso_target
          (windowLowerHomologyIso Λ N b j (by omega)).symm _ (ext i j hj (by omega) hi hi')
      rw [hg,zl,zero_comp]
    · exact ((t₀).isZero N b a (by omega)).eq_of_tgt _ _

/-- If the target has cohomology in [a,0] and the source in degrees at most
zero, the Ext groups on the diagonal of total degree zero control every
morphism. -/
theorem window_hom_eq_zero_of_ext (K N : D₀) (a : ℤ)
    (leK : K.IsLE 0) (geN : N.IsGE a) (leN : N.IsLE 0)
    (ext : ∀ i j : ℤ, a ≤ j → j ≤ i → i ≤ 0 →
      Subsingleton (Abelian.Ext.{1} ((H i).obj K) ((H j).obj N) (i-j).toNat))
    (f : K ⟶ N) : f = 0 :=
  window_to_bounded Λ K leK a ((-a).toNat+1) 0 N (by omega) geN leN
    (fun i j hj _ hi hi' ↦ ext i j hj hi hi') f

end DimensionGrowth.Fourier
