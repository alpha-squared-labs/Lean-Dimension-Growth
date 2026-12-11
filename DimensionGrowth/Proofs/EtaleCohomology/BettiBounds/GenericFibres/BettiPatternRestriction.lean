/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiPatternCompactExcision

/-! Restriction of the whole pattern functor, including its action on
morphisms, to an arbitrary scheme with constant test profile. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {X Y : Scheme.{0}} {R : Type} [CommRing R]
local notation "Sh" => ModSheaf X R
local notation "pb" f:arg => arithmeticPullback f (ModuleCat.{0} R)

/-- Exactly the matching leaf acts as the original cut on a test
scheme with constant outcomes. Its comparison is functorial in the
input coefficient sheaf. Every other leaf has zero pullback. -/
theorem patternCut_pullback {m : ℕ} (U : Fin m → X.Opens) (v w : Fin m → Bool)
    (L : Sh ⥤ Sh) (f : Y ⟶ X) (dec : ∀ i (y : Y), f y ∈ U i ↔ w i = true) :
    (v = w → Nonempty (patternCut U v L ⋙ pb f ≅ L ⋙ pb f)) ∧
    (v ≠ w → ∀ F, IsZero ((pb f).obj ((patternCut U v L).obj F))) := by
  induction m generalizing L with
  | zero => exact ⟨fun _ ↦ ⟨Iso.refl _⟩,fun h ↦ (h (Subsingleton.elim ..)).elim⟩
  | succ m ih =>
    let L' := L ⋙ testPiece (U 0) (v 0)
    obtain ⟨onTail,offTail⟩ := ih (Fin.tail U) (Fin.tail v) (Fin.tail w) L' (fun i ↦ dec i.succ)
    obtain ⟨⟨e⟩,off⟩ := testPiece_pullback (R := R) (U 0) (w 0) f (dec 0)
    constructor
    · rintro rfl
      exact ⟨(onTail rfl).some ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L e⟩
    · intro h F
      by_cases ht : Fin.tail v = Fin.tail w
      · have h₀ : v 0 ≠ w 0 := by
          intro eq
          apply h
          rw [← Fin.cons_self_tail v,← Fin.cons_self_tail w,eq,ht]
        have flip (a b : Bool) (hne : a ≠ b) : a = !b := by
          cases a <;> cases b <;> first | rfl | exact (hne rfl).elim
        have other := flip (v 0) (w 0) h₀
        have z : IsZero ((pb f).obj (L'.obj F)) := by
          change IsZero ((pb f).obj ((testPiece (U 0) (v 0)).obj (L.obj F)))
          rw [other]
          exact off (L.obj F)
        exact z.of_iso ((onTail ht).some.app F)
      · exact offTail ht F

end DimensionGrowth.BettiPhaseGraph
