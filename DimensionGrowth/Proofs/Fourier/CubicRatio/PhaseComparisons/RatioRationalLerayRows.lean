/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioRationalCompactLeray
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalMorphisms

/-! The compact Leray cutoff with the actual coefficient diagrams
viewed in the category in which multiplication by two is inverted. -/
public noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace DimensionGrowth.RatioLeray
open EtaleCompactSections EtaleBaseChange EtaleLinearHom EndpointOrthogonality DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem increase {M : Type*} [AddMonoid M] (x : M) {r s : ℕ} (le : r ≤ s)
    (h : (2^r : ℕ) • x = 0) : (2^s : ℕ) • x = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,mul_comm,mul_smul,h,smul_zero]

variable {K R : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)] [CommRing R]
    {X Y : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Spec (.of K)) (A : TauCeti.Compactification f)
    (D : TauCeti.Compactification g) (B : TauCeti.Compactification (f ≫ g))
    {J : Type} [SmallCategory J] (T : J ⥤ ModSheaf X R)
local notation "H" j:arg n:arg => fourierCompactModuleFunctor j R n
local notation "row" q:arg => T ⋙ chartCompactHigherImage A R q
local notation "Q" C:arg => (binaryDenominators C).Q

/-- Rational vanishing of the higher relative rows and the degree-two
compact cohomology of row u, as diagrams across all precisions, gives
the actual specialized compact cohomological cutoff in every degree
above u+1. -/
theorem curveTop_of_rationalRows (dim : topologicalKrullDim D.Xbar ≤ 1)
    (binary : ∀ a, ∃ r : ℕ, (2^r : ℕ) • 𝟙 (T.obj a) = 0) (u : ℕ)
    (higher : ∀ q, u < q → IsZero ((Q (J ⥤ ModSheaf Y R)).obj (row q)))
    (top : IsZero ((Q (J ⥤ ModuleCat.{0} R)).obj ((row u) ⋙ H D.j 2)))
    {L : Type} [Field L] [NeZero (2 : L)] (χ : R →+* L) (d : ℕ) (above : u+2 ≤ d) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} χ).obj (limit (T ⋙ H B.j d))) := by
  classical
  obtain ⟨b, hb⟩ := (binaryLocalization_isZero_iff _ _).mp top
  have choices (q : Fin (d+1)) : ∃ e : ℕ, u < q.val → (2^e : ℕ) • 𝟙 (row q.val) = 0 := by
    by_cases gt : u < q.val
    · obtain ⟨e, he⟩ := (binaryLocalization_isZero_iff _ _).mp (higher _ gt)
      exact ⟨e,fun _ ↦ he⟩
    · exact ⟨0,fun h ↦ (gt h).elim⟩
  choose ex hex using choices
  let s := b + ∑ q, ex q
  have le (q : Fin (d+1)) : ex q ≤ s :=
    (Finset.single_le_sum (f := ex) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans (Nat.le_add_left ..)
  apply curveTop_specializes f g A D B T dim binary u d (2^s) above _ _ χ (by simp [NeZero.ne (2:L)])
  · intro a q gt qd
    let i : Fin (d+1) := ⟨q,by omega⟩
    let E := (evaluation J (ModSheaf Y R)).obj a
    have z := congrArg (fun h ↦ E.map h) (increase _ (le i) (hex i gt))
    have h : (2^s : ℕ) • 𝟙 (E.obj (row i.val)) = 0 := by
      simpa only [E.map_nsmul,E.map_id,E.map_zero] using z
    simpa [E,i] using h
  · intro a x
    let E := (evaluation J (ModuleCat.{0} R)).obj a
    have z := congrArg (fun h ↦ E.map h) (increase _ (show b ≤ s from Nat.le_add_right b _) hb)
    have ann : (2^s : ℕ) • 𝟙 (E.obj ((row u) ⋙ H D.j 2)) = 0 := by
      simpa only [E.map_nsmul,E.map_id,E.map_zero] using z
    have ann' : (2^s : ℕ) • 𝟙 ((H D.j 2).obj ((chartCompactHigherImage A R u).obj (T.obj a))) = 0 := by
      simpa [E] using ann
    simpa only [ModuleCat.hom_nsmul,LinearMap.smul_apply,ModuleCat.hom_id,LinearMap.id_apply,
      ModuleCat.hom_zero,LinearMap.zero_apply] using congrArg (fun h ↦ (ModuleCat.Hom.hom h) x) ann'

end DimensionGrowth.RatioLeray
