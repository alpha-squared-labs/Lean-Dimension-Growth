/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictCechExact
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictDerivedSections

/-! The strict-local description of higher direct-image stalks (Stacks Project, 03Q9)
for an affine morphism with affine source. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleField
open EtaleCompactSections EtaleBaseChange EtaleCech
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {A T : Scheme.{0}} {Ω R : Type} [Field Ω] [IsSepClosed Ω] [CommRing R]
    (t : Spec (.of Ω) ⟶ A) (f : T ⟶ A) [IsAffineHom f]
local notation "M" => ModuleCat.{0} R
local notation "c₀" => (Over.pullback f).mapCone (EtaleBaseChange.chartOverCone t)
local notation "s" => (c₀).pt.hom

/-- On the strict-local fibre of an affine morphism the pullback of any injective
module sheaf passes every affine Čech test in positive degrees. -/
theorem strictFibre_injective_affineCechAcyclic (I : Sheaf T.smallEtaleTopology M) [Injective I] :
    affineCechAcyclic R ((arithmeticPullback (s) M).obj I) := by
  let D := chartEtaleDiagram t ⋙ etaleBaseChange f
  have aff (i : smallPointedChart t) : IsAffine (D.obj i).left :=
    inferInstanceAs (IsAffine ((strictFibreDiagram t f).obj i))
  exact etaleLimit_injective_affineCechAcyclic D (c₀) I (isLimitOfPreserves _ (EtaleBaseChange.chartOverIsLimit t))

/-- In every degree the geometric stalk of the higher direct image is the
cohomology of the strict-local fibre, naturally in the module sheaf. -/
@[no_expose] def strictDirectImageCohomology [IsAffine T] (q : ℕ) :
    (push f R).rightDerived q ⋙ (Scheme.pointSmallEtale t).sheafFiber ≅ arithmeticPullback (s) M ⋙
      ((sheafSections (c₀).pt.left.smallEtaleTopology M).obj (op (baseObject (c₀).pt.left))).rightDerived q :=
  strictDirectImageCohomologyOfCech t f (fun I _ ↦ strictFibre_injective_affineCechAcyclic t f I) q
end DimensionGrowth.EtaleField
