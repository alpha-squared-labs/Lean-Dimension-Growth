/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Category.Preorder
public import StacksFrontier.CategoryTheory.Abelian.StrictLAdicTower

/-! Reduction to precision ℓ for an integral coefficient diagram. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
variable {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]

/-- The sequence from level n into n+1 and then onto level zero is short exact.
Each composite of the inclusion and the adjacent projection is multiplication by ℓ. -/
@[expose] def HasFirstCoefficientReductions (ℓ : ℕ) (S : ℕᵒᵖ ⥤ C) : Prop :=
  ∀ n : ℕ, ∃ u : S.obj (op n) ⟶ S.obj (op (n+1)),
    S.map (homOfLE n.le_succ).op ≫ u = ℓ • 𝟙 _ ∧
    u ≫ S.map (homOfLE n.le_succ).op = ℓ • 𝟙 _ ∧
    ∃ z : u ≫ S.map (homOfLE (Nat.zero_le (n+1))).op = 0,
      (ShortComplex.mk u _ z).ShortExact

/-- Descend the actual reduction maps and their exactness along a fully faithful
additive change of coefficients, compatibly with the given tower comparison. -/
theorem firstCoefficientReductions_of_lift (ℓ : ℕ) (J : C ⥤ E) [J.Additive] [J.Faithful] [J.Full]
    (S : ℕᵒᵖ ⥤ C) (T : ℕᵒᵖ ⥤ E) (e : S ⋙ J ≅ T) (h : HasFirstCoefficientReductions ℓ T) :
    HasFirstCoefficientReductions ℓ S := by
  intro n
  let a := (e.app (op n))
  let b := (e.app (op (n+1)))
  let c := (e.app (op 0))
  let step := (homOfLE n.le_succ).op
  let red := (homOfLE (Nat.zero_le (n+1))).op
  obtain ⟨i,ri,ir,zi,si⟩ := h n
  let u := J.preimage (a.hom ≫ i ≫ b.inv)
  have ui : J.map u ≫ b.hom = a.hom ≫ i := by simp [u]
  have rs : J.map (S.map step) ≫ a.hom = b.hom ≫ T.map step := e.hom.naturality step
  have qs : J.map (S.map red) ≫ c.hom = b.hom ≫ T.map red := e.hom.naturality red
  have ur : S.map step ≫ u = ℓ • 𝟙 _ := by
    apply J.map_injective
    apply (cancel_mono b.hom).mp
    rw [J.map_comp, Category.assoc, ui, ← Category.assoc, rs, Category.assoc, ri,
      J.map_nsmul, J.map_id, Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.id_comp, Category.comp_id]
  have ru : u ≫ S.map step = ℓ • 𝟙 _ := by
    apply J.map_injective
    apply (cancel_mono a.hom).mp
    rw [J.map_comp, Category.assoc, rs, ← Category.assoc, ui, Category.assoc, ir,
      J.map_nsmul, J.map_id, Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.id_comp, Category.comp_id]
  have z : u ≫ S.map red = 0 := by
    apply J.map_injective
    apply (cancel_mono c.hom).mp
    rw [J.map_comp, Category.assoc, qs, ← Category.assoc, ui, Category.assoc, zi, comp_zero, J.map_zero, zero_comp]
  refine ⟨u, ur, ru, z, ShortExact.reflects_shortExact_of_faithful J ?_⟩
  let iso : (ShortComplex.mk u (S.map red) z).map J ≅ ShortComplex.mk i (T.map red) zi :=
    ShortComplex.isoMk a b c ui.symm qs.symm
  exact ShortComplex.shortExact_of_iso iso.symm si

open CategoryTheory.LAdicTower CategoryTheory.Abelian in
/-- A strict tower with pow-exact levels has the required reductions.
The inclusions are the actual Verschiebung morphisms. -/
theorem firstCoefficientReductions_of_strict (ℓ : ℕ) (T : ℕᵒᵖ ⥤ C) (h : IsStrict T ℓ)
    (flat : ∀ n, PowExact ℓ (n+1) (T.obj (op n))) : HasFirstCoefficientReductions ℓ T := by
  intro n
  let u := verschiebungMap T h.verschiebung n.le_succ
  have hu : u = h.verschiebung n := verschiebungMap_succ T h.verschiebung n
  refine ⟨u, (by rw [hu]; exact h.isVerschiebung.t_v n), (by rw [hu]; exact h.isVerschiebung.v_t n),
    h.verschiebungMap_towerMap_eq_zero n 0 (n+1) rfl, h.shortExact flat n 0 (n+1) rfl⟩

end DimensionGrowth.Deligne
