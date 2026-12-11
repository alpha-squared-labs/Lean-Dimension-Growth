/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericStrictCurve
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneBoundaryInertiaStalk

/-! At the canonical geometric generic point the chosen point itself is the
limit of the pointed affine étale neighbourhoods. The resulting comparison
of strict and geometric fibres commutes with the projection to the source. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable (X : Scheme.{0}) [IsReduced X] [IrreducibleSpace X]
local notation "η" => genericPoint X
local notation "κ" => X.residueField (η)
local notation "E" => SeparableClosure (κ)
local notation "s" => geometricPoint (η)
local notation "G" => etaleCartierRingGerm (s)
local notation "g" => (chartOverCone (s)).pt.hom
local notation "l" => (Deligne.strictLocalizationPoint (s)).left

/-- The given separable residue closure maps isomorphically onto the
strict localization constructed as the limit of actual étale charts. -/
theorem fourierGenericStrictPoint_isIso : IsIso (l) := by
  let := (fourierGenericGeometricGerm_isField (s) (geometricPoint_image _)).toField
  have : IsSepClosed (G) := fourierGenericGeometricGerm_isSepClosed (s) (geometricPoint_image _)
  let j : G →+* E := (Spec.preimage (l)).hom
  have fac : (l) ≫ (g) = (s) := Over.w (Deligne.strictLocalizationPoint (s))
  let pair := (Scheme.SpecToEquivOfField (G) X) (g)
  have hx : pair.1 = η := by
    change (g) (IsLocalRing.closedPoint (G)) = η
    rw [Subsingleton.elim (IsLocalRing.closedPoint (G)) ((l) (default : Spec (.of E)))]
    exact (congrArg (fun f : Spec (.of E) ⟶ X ↦ f default) fac).trans (geometricPoint_image _)
  obtain ⟨i,hi⟩ : ∃ i : (κ) ⟶ CommRingCat.of (G), Spec.map i ≫ X.fromSpecResidueField (η) = (g) := by
    have eq := (Scheme.SpecToEquivOfField (G) X).symm_apply_apply (g)
    change (Scheme.SpecToEquivOfField (G) X).symm pair = (g) at eq
    generalize hpair : pair = v at hx eq
    obtain ⟨z,φ⟩ := v
    change z = η at hx
    subst z
    exact ⟨φ,eq⟩
  have comp : j.comp i.hom = algebraMap (κ) (E) := by
    change (i ≫ Spec.preimage (l)).hom = (CommRingCat.ofHom (algebraMap (κ) (E))).hom
    apply congrArg (fun h : (κ) ⟶ CommRingCat.of (E) ↦ h.hom)
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecResidueField (η))).mp
    change Spec.map (i ≫ Spec.preimage (l)) ≫ X.fromSpecResidueField (η) = (s)
    rw [Spec.map_comp, Category.assoc, hi, Spec.map_preimage]
    exact fac
  let := i.hom.toAlgebra
  let := j.toAlgebra
  have : IsScalarTower (κ) (G) (E) := IsScalarTower.of_algebraMap_eq' comp.symm
  have : Algebra.IsSeparable (G) (E) := Algebra.isSeparable_tower_top_of_isSeparable (κ) (G) (E)
  have bij : Function.Bijective j := ⟨j.injective, IsSepClosed.algebraMap_surjective (G) (E)⟩
  let e := (RingEquiv.ofBijective j bij).toCommRingCatIso
  have eq : (l) = (Scheme.Spec.mapIso e.op).hom := (Spec.map_preimage (l)).symm
  rw [eq]
  infer_instance

/-- The identification at the generic point is over the base, so it
persists after pulling back any morphism and preserves the coefficient map. -/
def fourierGenericStrictFibreIso {T : Scheme.{0}} (f : T ⟶ X) :
    (strictFibreCone (s) f).pt ≅ pullback (s) f := by
  have := fourierGenericStrictPoint_isIso X
  let a := asIso (l)
  exact asIso (pullback.map (g) f (s) f a.inv (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, ← cancel_epi a.hom, Iso.hom_inv_id_assoc]; exact Over.w (Deligne.strictLocalizationPoint (s)))
    (by simp))

@[reassoc (attr := simp)] theorem fourierGenericStrictFibreIso_over {T : Scheme.{0}} (f : T ⟶ X) :
    (fourierGenericStrictFibreIso X f).hom ≫ pullback.snd (s) f = pullback.snd (g) f := by
  simp [fourierGenericStrictFibreIso]

end DimensionGrowth
