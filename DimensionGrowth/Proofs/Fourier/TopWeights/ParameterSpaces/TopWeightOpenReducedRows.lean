/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightReducedBaseChangeRows

/-! Compare a compact row computed on a second cartesian chart of the
reduced source with the two successive inverse images of the original row. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable {R : Type} [CommRing R]
local notation "row" h:arg C:arg i:arg => lowerShriekHomology R (h) (C) (i)
local notation "pull" u:arg => etaleModuleInverseImage.{0,0} R (u)

/-- After cartesian base change, a surjective closed immersion and a
further cartesian base change, pull the source coefficients by the single
composite. The resulting native compact rows recover the original tower. -/
def openReducedBaseChange_compactRowIso {X S Y T Z A W : Scheme.{0}} {g : X ⟶ S}
    {a : Y ⟶ X} {h : Y ⟶ T} {τ : T ⟶ S} (sq : IsPullback a h g τ)
    (r : Z ⟶ Y) [IsClosedImmersion r] [Surjective r] [IsSeparated h] [LocallyOfFiniteType h]
    [CompactSpace Z] [QuasiSeparatedSpace Z] [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace T] [QuasiSeparatedSpace T]
    {u : A ⟶ Z} {q : A ⟶ W} {w : W ⟶ T} (sq' : IsPullback u q (r ≫ h) w)
    [CompactSpace W] [QuasiSeparatedSpace W] [IsSeparated q] [LocallyOfFiniteType q] [QuasiCompact q]
    (J : CompactificationOf (Over.mk g)) (L : CompactificationOf (Over.mk (r ≫ h))) (M : CompactificationOf (Over.mk q))
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} R X) (tors : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0) (i : ℤ) :
    (D ⋙ pull (u ≫ r ≫ a)) ⋙ row q M i ≅ ((D ⋙ row g J i) ⋙ pull τ) ⋙ pull w := by
  let e (v : Z ⟶ X) := Functor.isoWhiskerLeft D (etaleModuleInverseImageCompIso R u v) ≪≫ (Functor.associator D (pull v) (pull u)).symm
  let e' := Functor.isoWhiskerLeft D (etaleModuleInverseImageCompIso R r a) ≪≫ (Functor.associator D (pull a) (pull r)).symm
  have ht (t : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 ((pull (r ≫ a)).obj (D.obj t)) = 0 := by
    obtain ⟨m,pos,eq⟩ := tors t
    exact ⟨m,pos,by rw [←(pull (r ≫ a)).map_id,←Functor.map_nsmul,eq,Functor.map_zero]⟩
  let b := compactRow_arbitraryBaseChangeIso sq' L M (D ⋙ pull (r ≫ a)) ht i
  let c := Functor.isoWhiskerRight e' (row (r ≫ h) L i) ≪≫ reducedBaseChange_compactRowIso r h (J.baseChange sq) L sq J D tors i
  exact Functor.isoWhiskerRight (e (r ≫ a)) (row q M i) ≪≫ b ≪≫ Functor.isoWhiskerRight c (pull w)

end DimensionGrowth.Deligne
