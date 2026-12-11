/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierUniversalReductionIsomorphisms
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierSystemAdditive
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientTowerAdjunction
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientSystems
import Mathlib.CategoryTheory.Functor.OfSequence

/-! A morphism between universal towers has a two-sided inverse up to a
specified integer when it has such inverses at each precision and each
set of possible inverse maps is finite. -/
public noncomputable section
open CategoryTheory CategoryTheory.Preadditive CategoryTheory.Limits Opposite
namespace DimensionGrowth.Fourier.CoefficientSystem
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)] [∀ n, Preadditive (C n)]
    {R : ∀ n, C n ⥤ C (n+1)} [∀ n, (R n).Additive] {X Y : CoefficientSystem R}

private def descendMap (hX : hasUniversalReductions R X) (Y : CoefficientSystem R) (n : ℕ)
    (f : X.level (n+1) ⟶ Y.level (n+1)) : X.level n ⟶ Y.level n :=
  (reductionEquiv (X.transition n) (hX n).some (Y.level n)).symm (f ≫ Y.transition n)

omit [∀ n, (R n).Additive] [∀ n, Preadditive (C n)] in
private theorem descendMap_spec (hX : hasUniversalReductions R X) (Y : CoefficientSystem R) (n : ℕ)
    (f : X.level (n+1) ⟶ Y.level (n+1)) :
    X.transition n ≫ (R n).map (descendMap hX Y n f) = f ≫ Y.transition n :=
  (reductionEquiv (X.transition n) (hX n).some (Y.level n)).apply_symm_apply _

/-- The same multiplier works on the entire tower, without assuming
that the inverses supplied at different precisions were compatible. -/
theorem exists_map_of_level_inverse_up_to (hX : hasUniversalReductions R X) (hY : hasUniversalReductions R Y)
    (f : X ⟶ Y) (c : ℕ) (finite : ∀ n, Finite (Y.level n ⟶ X.level n))
    (inverse : ∀ n, ∃ g : Y.level n ⟶ X.level n, f.app n ≫ g = c • 𝟙 _ ∧ g ≫ f.app n = c • 𝟙 _) :
    ∃ g : Y ⟶ X, f ≫ g = c • 𝟙 X ∧ g ≫ f = c • 𝟙 Y := by
  let I (n : ℕ) := {g : Y.level n ⟶ X.level n // f.app n ≫ g = c • 𝟙 _ ∧ g ≫ f.app n = c • 𝟙 _}
  let reduce (n : ℕ) (g : I (n+1)) : I n := by
    let v := descendMap hY X n g.val
    have hv := descendMap_spec hY X n g.val
    refine ⟨v,?_,?_⟩
    · apply (reductionEquiv (X.transition n) (hX n).some (X.level n)).injective
      change X.transition n ≫ (R n).map (f.app n ≫ v) = X.transition n ≫ (R n).map (c • 𝟙 _)
      rw [Functor.map_comp,← Category.assoc,f.naturality,Category.assoc,hv,←Category.assoc,g.property.1]
      simp only [Functor.map_nsmul,(R n).map_id,nsmul_comp,comp_nsmul,Category.id_comp,Category.comp_id]
    · apply (reductionEquiv (Y.transition n) (hY n).some (Y.level n)).injective
      change Y.transition n ≫ (R n).map (v ≫ f.app n) = Y.transition n ≫ (R n).map (c • 𝟙 _)
      rw [Functor.map_comp,←Category.assoc,hv,Category.assoc,f.naturality,←Category.assoc,g.property.2]
      simp only [Functor.map_nsmul,(R n).map_id,nsmul_comp,comp_nsmul,Category.id_comp,Category.comp_id]
  let J := Functor.ofOpSequence (C := Type v) (X := I) fun n ↦ ↾(reduce n)
  have (n : ℕᵒᵖ) : Finite (J.obj n) := by
    have := finite n.unop
    exact Finite.of_injective (fun g : I n.unop ↦ g.val) Subtype.val_injective
  have (n : ℕᵒᵖ) : Nonempty (J.obj n) := (inverse n.unop).elim (fun g h ↦ ⟨⟨g,h⟩⟩)
  obtain ⟨s,hs⟩ := nonempty_sections_of_finite_inverse_system J
  let g : Y ⟶ X := ⟨fun n ↦ (s (op n)).val,fun n ↦ by
    have h := hs (homOfLE (Nat.le_succ n)).op
    dsimp only [J] at h
    rw [Functor.ofOpSequence_map_homOfLE_succ] at h
    change reduce n (s (op (n+1))) = s (op n) at h
    rw [←h]
    exact descendMap_spec hY X n _⟩
  exact ⟨g,Hom.ext (by funext n; exact (s (op n)).property.1),Hom.ext (by funext n; exact (s (op n)).property.2)⟩

end DimensionGrowth.Fourier.CoefficientSystem
