/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierCompositeCohomology
public import StacksFrontier.Algebra.Homology.DerivedCategory.CompositeDegreeVanishing
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Uniform exponents on the antidiagonal of the compact Leray sequence
on the binary cubic ratio line. Truncation triangles multiply the
annihilators of their two outer terms. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe v
namespace DimensionGrowth.RatioLeray
open Stacks.BoundedCohomologicalDimension
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type*} [Ring R]

/-- The chosen annihilator is unchanged by a module isomorphism. -/
theorem annihilator_of_iso {X Y : ModuleCat.{v} R} (e : X ≅ Y) (m : ℕ) (h : ∀ x : X, m • x = 0) :
    ∀ y : Y, m • y = 0 := fun y ↦ e.toLinearEquiv.symm.injective (by
      simpa only [map_nsmul,map_zero] using h (e.toLinearEquiv.symm y))

private theorem exactMiddle (A : ShortComplex (ModuleCat.{v} R)) (exact : A.Exact) (m n : ℕ)
    (left : ∀ x : A.X₁, m • x = 0) (right : ∀ x : A.X₃, n • x = 0) :
    ∀ y : A.X₂, (m*n) • y = 0 := by
  intro y
  obtain ⟨x, hx⟩ := A.moduleCat_exact_iff.mp exact (n • y) (by
    change A.g.hom (n • y) = 0
    rw [map_nsmul,right])
  rw [mul_smul,←hx]
  exact (map_nsmul A.f.hom m x).symm.trans (by rw [left,map_zero])

section Postnikov
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    [HasDerivedCategory (ModuleCat.{v} R)] (G : DerivedCategory.Plus C ⥤ DerivedCategory (ModuleCat.{v} R))
    [G.CommShift ℤ] [G.IsTriangulated] (j : ℤ)
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat R) j
local notation "D" q:arg => DerivedCategory.Plus.homologyFunctor C q
local notation "single" q:arg => DerivedCategory.Plus.singleFunctor C q
local notation "layer" q:arg => (single q) ⋙ G ⋙ (H)

omit [G.CommShift ℤ] [G.IsTriangulated] in
private theorem singleDegree (K : DerivedCategory.Plus C) (q : ℤ) [K.IsGE q] [K.IsLE q] (m : ℕ)
    (h : ∀ x : (layer q).obj ((D q).obj K), m • x = 0) :
    ∀ x : (H).obj (G.obj K), m • x = 0 := by
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_plus_singleFunctor_obj K q
  let co := (D q).mapIso e ≪≫ (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := C) q).app M
  exact annihilator_of_iso (((layer q).mapIso co) ≪≫ (G ⋙ (H)).mapIso e.symm) m h

/-- On a window of length n+1, a single multiplier m on each ordinary
cohomology contribution gives the multiplier m^(n+1) on the total group. -/
theorem bounded (m : ℕ) (a : ℤ) (n : ℕ) (K : DerivedCategory.Plus C)
    (lo : K.IsGE a) (hi : K.IsLE (a+n))
    (rows : ∀ q : ℤ, a ≤ q → q ≤ a+n → ∀ x : (layer q).obj ((D q).obj K), m • x = 0) :
    ∀ x : (H).obj (G.obj K), m^(n+1) • x = 0 := by
  induction n generalizing K with
  | zero =>
    have : K.IsLE a := by simpa using hi
    simpa using singleDegree G j K a m (rows a le_rfl (by simp))
  | succ n ih =>
    let b := a+(n:ℤ)+1
    let t := DerivedCategory.Plus.TStructure.t (C := C)
    let T := (t.triangleLEGE (b-1) b (by omega)).obj K
    have d := G.map_distinguished T (t.triangleLEGE_distinguished (b-1) b (by omega) K)
    have lower : T.obj₁.IsGE a := by
      change ((t.truncLE (b-1)).obj K).IsGE a
      infer_instance
    have hl := ih T.obj₁ lower (t.isLE_truncLE_obj K (b-1) (a+n) (by omega)) (fun q aq qb ↦ by
      have iso := @asIso _ _ _ _ ((D q).map ((t.truncLEι (b-1)).app K))
        (isIso_plus_homologyMap_truncLEι K (b-1) q (by omega))
      exact annihilator_of_iso ((layer q).mapIso iso.symm) m (rows q aq (by push_cast; omega)))
    have : T.obj₃.IsGE b := by
      change ((t.truncGE b).obj K).IsGE b
      infer_instance
    have : T.obj₃.IsLE b := by
      have : K.IsLE b := by simpa [b,Nat.cast_succ,add_assoc] using hi
      change ((t.truncGE b).obj K).IsLE b
      infer_instance
    have iso : IsIso ((D b).map T.mor₂) := DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app b b le_rfl K
    have hr := singleDegree G j T.obj₃ b m (annihilator_of_iso ((layer b).mapIso (asIso ((D b).map T.mor₂)))
      m (rows b (by omega) (by push_cast; omega)))
    rw [pow_succ m (n+1)]
    exact exactMiddle _ (DerivedCategory.HomologySequence.exact₂ (G.mapTriangle.obj T) d j) _ _ hl hr

/-- A bounded-below complex with no negative cohomology has only the
first n+1 ordinary contributions to degree n of a left t-exact image. -/
theorem nonnegative (m n : ℕ) (K : DerivedCategory.Plus C) (lo : K.IsGE 0)
    (right : ∀ (L : DerivedCategory.Plus C) (a : ℤ), L.IsGE a → (G.obj L).IsGE a)
    (rows : ∀ q : ℕ, q ≤ n → ∀ x : ((DerivedCategory.Plus.singleFunctor C (q : ℤ)) ⋙ G ⋙
      DerivedCategory.homologyFunctor (ModuleCat.{v} R) (n : ℤ)).obj ((D (q : ℤ)).obj K), m • x = 0) :
    ∀ x : (DerivedCategory.homologyFunctor (ModuleCat.{v} R) (n : ℤ)).obj (G.obj K), m^(n+1) • x = 0 := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let T := (t.triangleLEGE n (n+1) rfl).obj K
  let hn := DerivedCategory.homologyFunctor (ModuleCat.{v} R) (n : ℤ)
  have d := G.map_distinguished T (t.triangleLEGE_distinguished n (n+1) rfl K)
  have low : T.obj₁.IsGE 0 := by
    change ((t.truncLE n).obj K).IsGE 0
    infer_instance
  have hi : T.obj₁.IsLE (0+(n:ℤ)) := t.isLE_truncLE_obj K n _ (by omega)
  have left := bounded G n m 0 n T.obj₁ low hi (fun q hq₀ hq ↦ by
    obtain ⟨q, rfl⟩ : ∃ q' : ℕ, q = q' := ⟨q.toNat, (Int.toNat_of_nonneg hq₀).symm⟩
    have l : q ≤ n := by omega
    let e := @asIso _ _ _ _ ((D (q : ℤ)).map ((t.truncLEι n).app K))
      (isIso_plus_homologyMap_truncLEι K n q (by omega))
    exact annihilator_of_iso (((DerivedCategory.Plus.singleFunctor C (q : ℤ)) ⋙ G ⋙ hn).mapIso e.symm) m (rows q l))
  have high : T.obj₃.IsGE ((n:ℤ)+1) := by
    change ((t.truncGE ((n:ℤ)+1)).obj K).IsGE _
    infer_instance
  have := right T.obj₃ _ high
  have vanish := (G.obj T.obj₃).isZero_of_isGE ((n:ℤ)+1) n (by omega)
  have : Subsingleton (hn.obj (G.obj T.obj₃)) := ModuleCat.subsingleton_of_isZero vanish
  intro x
  rw [← Nat.mul_one (m^(n+1))]
  exact exactMiddle _ (DerivedCategory.HomologySequence.exact₂ (G.mapTriangle.obj T) d (n:ℤ))
    (m^(n+1)) 1 left (fun _ ↦ @Subsingleton.elim (hn.obj (G.obj T.obj₃)) this _ _) x

end Postnikov

section Composite
open Stacks.DerivedIndexing
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] commShiftRightDerivedFunctorPlus natTransCommShiftRightDerivedFunctorPlusUnit
  isTriangulated_rightDerivedFunctorPlus

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [EnoughInjectives A] [EnoughInjectives B]
    (F : A ⥤ B) (S : B ⥤ ModuleCat.{v} R) [F.Additive] [S.Additive] [F.PreservesInjectiveObjects]

/-- A uniform multiplier on the nth Leray antidiagonal gives a uniform
power of that multiplier on the nth ordinary derived composite. -/
theorem composite (X : A) (n m : ℕ)
    (rows : ∀ q ≤ n, ∀ x : (S.rightDerived (n-q)).obj ((F.rightDerived q).obj X), m • x = 0) :
    ∀ x : ((F ⋙ S).rightDerived n).obj X, m^(n+1) • x = 0 := by
  let K₀ := (DerivedCategory.Plus.singleFunctor A 0).obj X
  let K := F.rightDerivedFunctorPlus.obj K₀
  let S' := S.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let hn := DerivedCategory.homologyFunctor (ModuleCat.{v} R) (n : ℤ)
  have lo : K.IsGE 0 := Functor.isGE_rightDerivedFunctorPlus_obj F _ 0
  have right (L : DerivedCategory.Plus B) (a : ℤ) (_ : L.IsGE a) : (S'.obj L).IsGE a := by
    have := Functor.isGE_rightDerivedFunctorPlus_obj S L a
    change (DerivedCategory.Plus.ι.obj (S.rightDerivedFunctorPlus.obj L)).IsGE a
    infer_instance
  have result := nonnegative S' m n K lo right (fun q le ↦ by
    let M := (DerivedCategory.Plus.homologyFunctor B (q : ℤ)).obj K
    let M₀ := (DerivedCategory.Plus.singleFunctor B 0).obj M
    let shift : (DerivedCategory.Plus.singleFunctor B (q : ℤ)).obj M ≅ M₀⟦-(q : ℤ)⟧ :=
      (((DerivedCategory.Plus.singleFunctors B).shiftIso (-(q:ℤ)) q 0 (by omega)).app M).symm
    let e : hn.obj (S'.obj ((DerivedCategory.Plus.singleFunctor B (q:ℤ)).obj M)) ≅
        (S.rightDerivedPlus (n-q : ℕ)).obj M :=
      hn.mapIso (S'.mapIso shift ≪≫ (S'.commShiftIso (-(q:ℤ))).app M₀) ≪≫
        ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) 0).shiftIso (-(q:ℤ)) n ((n-q : ℕ):ℤ) (by omega)).app (S'.obj M₀)
    exact annihilator_of_iso ((S.rightDerived (n-q)).mapIso ((rightDerivedIso F q).app X) ≪≫
      (rightDerivedIso S (n-q)).app M ≪≫ e.symm) m (rows q le))
  exact annihilator_of_iso ((hn.mapIso (DerivedCategory.Plus.ι.mapIso ((rightDerivedPlusCompIso F S).app K₀))).symm ≪≫
    ((rightDerivedIso (F ⋙ S) n).app X).symm) _ result

end Composite

end DimensionGrowth.RatioLeray
