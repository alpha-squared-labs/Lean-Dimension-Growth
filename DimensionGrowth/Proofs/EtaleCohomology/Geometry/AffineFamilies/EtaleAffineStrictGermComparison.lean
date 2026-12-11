/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictLocalSchemeComparison
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictParameterProjection

/-! On an affine scheme, the small étale structure-ring stalk and the
Stacks strict local ring agree over the original coordinate ring. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleBaseChange
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of R))

/-- The map on global affine coordinates used by the small étale stalk. -/
def smallEtaleAffineGerm : R →+* etaleCartierRingGerm s :=
  (baseEtaleRingHom s).comp (Scheme.ΓSpecIso (.of R)).inv.hom

/-- Its spectrum is the structure map of the limit of pointed affine charts. -/
theorem spec_smallEtaleAffineGerm :
    Spec.map (CommRingCat.ofHom (smallEtaleAffineGerm s)) = (chartOverCone s).pt.hom := by
  let i : smallPointedChart s := IsCofiltered.nonempty.some
  let U := (chartEtaleDiagram s).obj i
  let y := ((chartInclusion s).obj i).val
  let g := (Scheme.pointSmallEtale s).toPresheafFiber U y (etaleRingSections _)
  have : IsAffine U.left := inferInstanceAs (IsAffine ((chartSchemes s).obj i))
  have : IsAffine ((𝟭 Scheme).obj U.left) := ‹IsAffine U.left›
  refine Eq.trans ?_ (Over.w ((chartOverCone s).π.app i))
  change _ = (Spec.map g ≫ U.left.isoSpec.inv) ≫ U.hom
  rw [Category.assoc, ← Scheme.isoSpec_inv_naturality (X := U.left) (Y := Spec (.of R)) U.hom, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  ext r
  exact (etaleRingGerm_appTop s U y ((Scheme.ΓSpecIso (.of R)).inv r)).symm

variable (B : BigEtaleSite.{0}) (hR : B.Contains (Spec (CommRingCat.of R)))
  (x : GeometricPoint (Spec (CommRingCat.of R)))
local notation "G" => etaleCartierRingGerm x.hom
local notation "A" => ↥(etaleLocalRing B (Spec (.of R)) hR x)
local instance : Algebra R (G) := (smallEtaleAffineGerm x.hom).toAlgebra
local instance : Algebra R (A) := (affineStrictGerm B hR x).toAlgebra

/-- The two presentations of the strict germ are isomorphic as R-algebras,
with their original affine coordinate maps. -/
def affineStrictGermComparison : (G) ≃ₐ[R] (A) := by
  let e := (Over.forget _).mapIso (strictLocalizationOverIso B _ hR x)
  let c : CommRingCat.of (G) ≅ CommRingCat.of (A) :=
    ⟨Spec.preimage e.inv, Spec.preimage e.hom,
      by apply Spec.map_injective; simp [Spec.map_comp],
      by apply Spec.map_injective; simp [Spec.map_comp]⟩
  refine AlgEquiv.ofCommutes c.commRingCatIsoToRingEquiv fun r ↦ ?_
  have w := Over.w (strictLocalizationOverIso B _ hR x).inv
  change e.inv ≫ (chartOverCone x.hom).pt.hom = strictHenselizationToBase B _ hR x at w
  rw [← spec_smallEtaleAffineGerm, ← spec_affineStrictGerm, ← Spec.map_preimage e.inv,
    ← Spec.map_comp] at w
  exact ConcreteCategory.congr_hom (Spec.map_injective w) r

end DimensionGrowth.EtaleNearbyCycles
