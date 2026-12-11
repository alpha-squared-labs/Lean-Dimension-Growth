/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteStrictLocalSection
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperBaseChangeFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyAffineDimension

/-! SGA 4 XII, 5.2(iii), in positive degrees for a finite morphism to a
strictly local base. Both the total space and its closed fibre split étale
covers. This verifies the canonical comparison at finite and rational precision. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomologicalComplex
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleSpecialization
namespace DimensionGrowth.EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (A : CommRingCat.{0}) [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
  {Y : Scheme.{0}} (f : Y ⟶ Spec A) [fin : IsFinite f]

include fin in
theorem finiteStrictLocalScheme_etaleSection {Z : Scheme.{0}} (u : Z ⟶ Y) [Etale u]
    (cover : Function.Surjective u) : ∃ s : Y ⟶ Z, s ≫ u = 𝟙 Y := by
  have : IsAffine Y := isAffine_of_isAffineHom f
  let e := Y.isoSpec
  let g := Spec.preimage (e.inv ≫ f)
  let : Algebra A Γ(Y,⊤) := g.hom.toAlgebra
  have hf : IsFinite (Spec.map g) := (Spec.map_preimage _).symm ▸ (inferInstanceAs (IsFinite (e.inv ≫ f)))
  have : Module.Finite A Γ(Y,⊤) := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff g).mp hf)
  have surj : Function.Surjective e.hom := fun x ↦ ⟨e.inv x,congrArg (fun h : Spec Γ(Y,⊤) ⟶ _ ↦ h x) e.inv_hom_id⟩
  obtain ⟨s,hs⟩ := finiteStrictLocal_etaleSection A Γ(Y,⊤) (u ≫ e.hom) (surj.comp cover)
  refine ⟨e.hom ≫ s,(cancel_mono e.hom).mp ?_⟩
  rw [Category.assoc,Category.assoc,hs,Category.comp_id,Category.id_comp]

variable {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation:max "sec" V:arg => (sheafSections (Scheme.smallEtaleTopology V) M).obj (op (baseObject V))
local notation "s₀" => HenselianPoint.localClosedPoint A

include fin in
theorem finiteStrictLocal_sections_exact : (sec Y).PreservesHomology := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  apply EtaleNearbyCycles.object_sections_exact_of_surjective
  intro F G m hm
  exact sections_surjective_of_splitEtale (fun Z ↦ finiteStrictLocalScheme_etaleSection A f Z.hom) m

theorem exact_rightDerived_succ_zero {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (d : C ⥤ D) [d.Additive] [d.PreservesHomology] (F : C) (n : ℕ) :
    IsZero ((d.rightDerived (n+1)).obj F) := by
  let I := InjectiveResolution.of F
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj d (n+1))
  rw [HomologicalComplex.homologyFunctor_obj, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
  exact (I.exact_succ n).map d

include fin in
theorem finiteStrictLocal_stalkToFibre_positive (F : Sheaf Y.smallEtaleTopology M) (n : ℕ) :
    IsIso (stalkToFibre f F s₀ (n+1)) := by
  have : (sec Y).PreservesHomology := finiteStrictLocal_sections_exact (R := R) A f
  let W := pullback f (s₀)
  let p := pullback.snd f (s₀)
  have : (sec W).PreservesHomology := EtaleNearbyCycles.finiteObject_sections_exact (baseObject W) p
  apply IsZero.isIso
  · exact (exact_rightDerived_succ_zero (sec Y) F n).of_iso (strictLocalHigherPush A f F (n+1))
  · exact exact_rightDerived_succ_zero (sec W) _ n

include fin in
theorem finiteStrictLocal_rationalStalkToFibre_positive (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    IsIso (rationalStalkToFibre f s₀ ℓ (n+1)) := by
  apply rationalStalkToFibre_isIso
  intro t
  exact finiteStrictLocal_stalkToFibre_positive A f _ n

end DimensionGrowth.EtaleBaseChange
