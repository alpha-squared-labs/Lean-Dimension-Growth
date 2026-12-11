/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictLocalNeighbourhoodLimit
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFinitePushforwardExact
/-! Finite direct image on the small étale site is exact over any base, for
module sheaves over any commutative ring. Consequently the canonical
base-change maps in positive degrees are invertible in every cartesian square. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomologicalComplex
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleBaseChange
namespace DimensionGrowth.EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : Y ⟶ X) [fin : IsFinite f]
local notation "bc" => etaleBaseChange f
include fin in
theorem finite_coverLiftsAt (W : X.Etale) (w : W.left) : EtaleCoverLiftsAt f W w := by
  intro T p _ surj
  let t := pullback.fst W.hom f
  let s := geometricPoint w
  obtain ⟨D,v,l,hl⟩ := finite_etaleCoverLifts_pointed s t p.left surj
  let N := Scheme.Etale.mk (D.hom ≫ W.hom)
  let u : N ⟶ W := MorphismProperty.Over.homMk D.hom rfl
  let a := (bc).map u
  let b : ((bc).obj N).left ⟶ ((etaleBaseChange t).obj D).left :=
    pullback.lift (pullback.fst N.hom f) a.left (pullback.lift_fst ..).symm
  have fac : (b ≫ l) ≫ p.left = a.left := by rw [Category.assoc,hl]; exact pullback.lift_snd ..
  let lift : (bc).obj N ⟶ T := MorphismProperty.Over.homMk (b ≫ l) (by
    rw [← MorphismProperty.Over.w p,← Category.assoc,fac]
    exact MorphismProperty.Over.w a)
  refine ⟨N,u,⟨v.left (default : Spec (.of (SeparableClosure (W.left.residueField w)))),?_⟩,lift,MorphismProperty.Over.Hom.ext fac⟩
  exact (congrArg (fun h : Spec (.of (SeparableClosure (W.left.residueField w))) ⟶ W.left ↦ h default) (Over.w v)).trans (geometricPoint_image w)

include fin in
theorem finite_coverLiftNeighborhoods : HasEtaleCoverLiftNeighborhoods f := by
  intro W w
  obtain ⟨A,j,_,hw,_⟩ := Scheme.exists_affine_mem_range_and_range_subset (x := w) (U := ⊤) (by simp)
  obtain ⟨v,hv⟩ := hw
  let N := Scheme.Etale.mk (j ≫ W.hom)
  exact ⟨N,MorphismProperty.Over.homMk j rfl,v,hv,inferInstanceAs (IsAffine (Spec A)),finite_coverLiftsAt f N v⟩

variable (R : Type) [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "Ab" => AddCommGrpCat.{0}

include fin in
theorem finite_push_exact : (push f R).PreservesHomology := by
  let τ := sheafCompose Y.smallEtaleTopology (forget₂ M Ab)
  let d := (bc).sheafPushforwardContinuous Ab X.smallEtaleTopology Y.smallEtaleTopology
  have : d.PreservesEpimorphisms := finiteDirectImage_preservesEpis f (finite_coverLiftNeighborhoods f)
  have : (push f R).PreservesEpimorphisms := by
    constructor
    intro F G m hm
    have : Sheaf.IsLocallySurjective m := (Sheaf.isLocallySurjective_iff_epi' (φ := m)).mpr hm
    have : Epi (τ.map m) := (Sheaf.isLocallySurjective_iff_epi' (φ := τ.map m)).mp
      ⟨fun y ↦ Presheaf.imageSieve_mem _ m.hom y⟩
    have : Sheaf.IsLocallySurjective (d.map (τ.map m)) :=
      (Sheaf.isLocallySurjective_iff_epi' (φ := d.map (τ.map m))).mpr (d.map_epi _)
    exact (Sheaf.isLocallySurjective_iff_epi' (φ := (push f R).map m)).mp
      ⟨fun y ↦ Presheaf.imageSieve_mem _ (d.map (τ.map m)).hom y⟩
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

include fin in
theorem finite_higherDirectImage_zero (F : Sheaf Y.smallEtaleTopology M) (n : ℕ) :
    IsZero (((push f R).rightDerived (n+1)).obj F) := by
  have : (push f R).PreservesHomology := finite_push_exact f R
  exact exact_rightDerived_succ_zero (push f R) F n

include fin in
theorem finite_stalkToFibre_positive {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (F : Sheaf Y.smallEtaleTopology M) (n : ℕ) : IsIso (stalkToFibre f F s (n+1)) := by
  let W := pullback f s
  let p := pullback.snd f s
  let d := (sheafSections W.smallEtaleTopology M).obj (op (baseObject W))
  have : d.PreservesHomology := EtaleNearbyCycles.finiteObject_sections_exact (baseObject W) p
  apply IsZero.isIso
  · exact Functor.map_isZero _ (finite_higherDirectImage_zero f R F n)
  · exact exact_rightDerived_succ_zero d _ n

include fin in
theorem finite_rationalStalkToFibre_positive {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) : IsIso (rationalStalkToFibre f s ℓ (n+1)) := by
  apply rationalStalkToFibre_isIso
  intro t
  exact finite_stalkToFibre_positive f _ s _ n

include fin in
theorem finite_baseChange_positive {Y' X' : Scheme.{0}} (g : X' ⟶ X) (a : Y' ⟶ Y) (b : Y' ⟶ X')
    (sq : IsPullback a b f g) (F : Sheaf Y.smallEtaleTopology M) (n : ℕ) :
    IsIso (higher f g a b sq.w F (n+1)) := by
  have : IsFinite b := MorphismProperty.of_isPullback sq ‹IsFinite f›
  apply IsZero.isIso
  · exact Functor.map_isZero (arithmeticPullback g M) (finite_higherDirectImage_zero f R F n)
  · exact finite_higherDirectImage_zero b R _ n

end DimensionGrowth.EtaleBaseChange
