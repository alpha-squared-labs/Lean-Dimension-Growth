/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierPrecision

/-! A diagram of epimorphisms whose levels are isomorphic to finite scalar
quotients can be compared with the reference tower simultaneously at all levels. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.BettiPhaseGraph
open EndpointOrthogonality
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C]

omit [Abelian C] in
private theorem finiteEnd_epi_isIso {X : C} [Finite (X ⟶ X)] (f : X ⟶ X) [Epi f] : IsIso f := by
  have inj : Function.Injective (fun g : X ⟶ X ↦ f ≫ g) := fun _ _ eq ↦ (cancel_epi f).mp eq
  obtain ⟨g,hg⟩ := (Finite.surjective_of_injective inj) (𝟙 X)
  change f ≫ g = 𝟙 X at hg
  exact ⟨g,hg,(cancel_epi f).mp (by rw [← Category.assoc,hg,Category.id_comp,Category.comp_id])⟩

private theorem scalarQuotient_of_epiSameLevels {X Y X' Y' : C} {a : ℕ}
    {p : X ⟶ Y} (Q : IsScalarQuotient p a) (f : X' ⟶ Y') [Epi f]
    (u : X ≅ X') (v : Y' ≅ Y) [Finite (Y ⟶ Y)] : IsScalarQuotient f a := by
  have : Epi p := Q.epi
  have ann : a • 𝟙 Y = 0 := (cancel_epi p).mp (by
    simpa only [Preadditive.comp_nsmul,Category.comp_id,comp_zero] using
      (show a • p = 0 by simpa only [Preadditive.nsmul_comp,Category.id_comp] using Q.zero))
  let g := u.hom ≫ f ≫ v.hom
  have kill : (a • 𝟙 X) ≫ g = 0 := by
    rw [Preadditive.nsmul_comp,Category.id_comp,← Category.comp_id g,← Preadditive.comp_nsmul,ann,comp_zero]
  obtain ⟨t,ht⟩ := Q.exact.desc' g kill
  have : Epi g := epi_comp _ _
  have : Epi t := epi_of_epi_fac ht
  have : IsIso t := finiteEnd_epi_isIso t
  refine scalarQuotient_of_iso Q u (asIso t ≪≫ v.symm) ?_
  change p ≫ t ≫ v.inv = u.hom ≫ f
  rw [← Category.assoc,ht]
  simp [g]

/-- Epimorphic transitions and finite endomorphisms suffice to choose
one compatible comparison if the reference diagram is given by intrinsic
scalar quotients. -/
@[no_expose] def precisionTowerIso_of_epi (F G : ℕᵒᵖ ⥤ C) (a : ℕ → ℕ)
    (epi : ∀ n : ℕ, Epi (F.map (homOfLE n.le_succ).op))
    (quot : ∀ n : ℕ, IsScalarQuotient (G.map (homOfLE n.le_succ).op) (a n))
    (fin : ∀ n, Finite (G.obj (op n) ⟶ G.obj (op n)))
    (levels : ∀ n, Nonempty (F.obj (op n) ≅ G.obj (op n))) : F ≅ G := by
  apply scalarQuotientTowerIso F G a _ quot _ levels
  · intro n
    have := epi n
    have := fin n
    exact scalarQuotient_of_epiSameLevels (quot n) _ (levels (n+1)).some.symm (levels n).some
  · intro n
    have := fin n
    let e := (levels n).some
    exact Finite.of_injective (fun i : F.obj (op n) ≅ G.obj (op n) ↦ e.inv ≫ i.hom)
      (fun i j h ↦ Iso.ext ((cancel_epi e.inv).mp h))

end DimensionGrowth.BettiPhaseGraph
