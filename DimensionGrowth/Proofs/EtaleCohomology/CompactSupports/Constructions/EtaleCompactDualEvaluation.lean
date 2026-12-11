/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCohomologyScalars
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-! Evaluation against a genuine sheaf morphism on the open, on compact
cohomology of a fixed compactification. Its scalar identity is proved
using the adjunction for extension by zero. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EtaleCompactSections

variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] {R : Type} [CommRing R]
  {F G : Sheaf U.smallEtaleTopology (ModuleCat.{0} R)}
local notation "E" => extensionByZero j R
set_option quotPrecheck false in
local notation "V" => sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})

theorem extensionByZero_smul_identity (r : R) (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} R)) :
    (E).map (r • 𝟙 F) = r • 𝟙 ((E).obj F) := by
  let adj := extensionByZeroAdjunction (R := R) j
  apply (adj.homEquiv F ((E).obj F)).injective
  rw [adj.homEquiv_unit, adj.homEquiv_unit]
  change adj.unit.app F ≫ (E ⋙ _).map (r • 𝟙 F) = _
  rw [← adj.unit.naturality]
  apply Sheaf.hom_ext
  ext W x
  exact ((adj.unit.app F).hom.app W).hom.map_smul r x

/-- Action on compact cohomology of a map on the open. In particular a
global dual section sends a compact class to constant-coefficient
compact cohomology, before choosing any trace on the latter. -/
def compactEvaluation (a : F ⟶ G) (i : ℕ) :
    moduleCohomology ((E).obj F) i →+ moduleCohomology ((E).obj G) i :=
  Sheaf.H.map ((V).map ((E).map a)) i

theorem compactEvaluation_scalar (a : F ⟶ G) (r : R) (i : ℕ)
    (x : moduleCohomology ((E).obj F) i) :
    compactEvaluation j a i (r • x) = compactEvaluation j ((r • 𝟙 F) ≫ a) i x := by
  have h : (coefficientEnd ((E).obj F) r).asHom = (V).map (r • 𝟙 ((E).obj F)) := by
    apply Sheaf.hom_ext
    ext W y
    rfl
  have comp : (coefficientEnd ((E).obj F) r).asHom ≫ (V).map ((E).map a) =
      (V).map ((E).map ((r • 𝟙 F) ≫ a)) := by
    rw [h, ← (V).map_comp, ← extensionByZero_smul_identity, (E).map_comp]
  let y : Sheaf.H.{0} (underlyingAbelian ((E).obj F)) i := x
  exact (Sheaf.H.map_comp_apply (coefficientEnd ((E).obj F) r).asHom ((V).map ((E).map a)) y).symm.trans
    (congrArg (fun v ↦ Sheaf.H.map v i y) comp)

/-- If a scalar fixes all integral classes and its specialization differs
from one, extension of scalars to the field is zero. -/
theorem extendScalars_zero_of_fixedScalar {A L : Type} [CommRing A] [Field L]
    (h : A →+* L) (M : ModuleCat.{0} A) {u : A}
    (nontriv : h u ≠ 1) (fixed : ∀ x : M, u • x = x) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} h).obj M) := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{0,0,0} h
  let T := (ModuleCat.extendScalars.{0,0,0} h).obj M
  let η := adj.unit.app M
  have vanish : η = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let y : T := η x
    have ex : h u • y = y := (η.hom.map_smul u x).symm.trans (congrArg η (fixed x))
    have killed : (h u - 1) • y = 0 := by rw [sub_smul, one_smul, ex, sub_self]
    change y = 0
    exact (smul_eq_zero.mp killed).resolve_left (sub_ne_zero.mpr nontriv)
  rw [IsZero.iff_id_eq_zero]
  apply (adj.homEquiv M T).injective
  rw [adj.homEquiv_id, adj.homEquiv_unit]
  change η = η ≫ _
  rw [vanish, zero_comp]

end DimensionGrowth.EtaleCompactSections
