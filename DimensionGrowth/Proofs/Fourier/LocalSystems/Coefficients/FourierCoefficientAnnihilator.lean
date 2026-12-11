/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyCohomologyBound

/-! Finite exponent for a sheaf on a common integral coefficient ring.
The annihilator is inherited by additive functors and quotient sheaves. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

theorem coefficientAnnihilator_map (A : C ⥤ D) [A.Additive] {F : C} {m : ℕ} (ann : m • 𝟙 F = 0) :
    m • 𝟙 (A.obj F) = 0 := by
  rw [← A.map_id,← A.map_nsmul,ann,A.map_zero]

theorem coefficientAnnihilator_epi {F G : C} (v : F ⟶ G) [Epi v] {m : ℕ} (ann : m • 𝟙 F = 0) :
    m • 𝟙 G = 0 := by
  apply (cancel_epi v).mp
  rw [Preadditive.comp_nsmul,Category.comp_id,comp_zero]
  simpa only [Preadditive.nsmul_comp,Category.id_comp,zero_comp] using congrArg (· ≫ v) ann

variable {R : Type} [CommRing R] {X : Scheme.{0}}
local notation "M" => ModuleCat.{0} R

theorem coefficientAnnihilator_of_ring (F : Sheaf X.smallEtaleTopology M) {m : ℕ} (ann : (m : R) = 0) :
    m • 𝟙 F = 0 := by
  apply (sheafToPresheaf X.smallEtaleTopology M).map_injective
  ext U x
  change m • x = 0
  rw [← Nat.cast_smul_eq_nsmul R,ann,zero_smul]

/-- The finite exponent on the integral coefficient sheaf gives precisely
the Stacks torsion predicate in the upper universe. -/
theorem coefficientAnnihilator_liftedTorsion (F : Sheaf X.smallEtaleTopology M) (m : ℕ)
    (pos : 0 < m) (ann : m • 𝟙 F = 0) :
    Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology
      ((sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}).obj (underlyingAbelian F)) := by
  intro U x
  refine ⟨⊤,X.smallEtaleTopology.top_mem U,fun T f _ ↦ ⟨m,pos,?_⟩⟩
  apply ULift.ext
  let P := (sheafSections X.smallEtaleTopology M).obj (op T)
  have : P.Additive := P.additive_of_preserves_binary_products
  have eq := coefficientAnnihilator_map P ann
  let y : P.obj F := F.obj.map f.op x.down
  exact congrArg (fun (g : P.obj F ⟶ P.obj F) ↦ g y) eq

end DimensionGrowth.EtaleCompactSections
