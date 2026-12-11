/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyCycles
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericBrauerFieldPoints
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveNormalizationStalks
import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverOrdinaryShapiro

/-! The affine neighbourhoods in SGA 7 I, Exposé I, Theorem 4.2(i).
For an affine geometric generic inclusion the inverse images of pointed
affine étale neighbourhoods are affine and have dimension at most that
of the generic fibre. When that fibre is locally quasi-finite over its
separably closed field, their positive cohomology vanishes. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {Y : Scheme.{0}} (V : Y.Etale)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : V.left ⟶ Spec (.of Ω)) [IsFinite p]
local notation "Ab" => AddCommGrpCat.{0}

/-- Exactness on an étale test object follows from surjectivity on global
sections of abelian quotient sheaves on that object. -/
theorem object_sections_exact_of_surjective
    (onto : ∀ {F G : Sheaf V.left.smallEtaleTopology Ab} (m : F ⟶ G) [Epi m],
      Function.Surjective (m.hom.app (op (baseObject V.left)))) :
    ((sheafSections Y.smallEtaleTopology (ModuleCat.{0} R)).obj (op V)).PreservesHomology := by
  let d := (sheafSections Y.smallEtaleTopology (ModuleCat.{0} R)).obj (op V)
  have : PreservesFiniteLimits d := inferInstanceAs (PreservesFiniteLimits
    (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{0} R) ⋙ (evaluation _ _).obj (op V)))
  have : d.PreservesEpimorphisms := by
    constructor
    intro F G m hm
    apply (ModuleCat.epi_iff_surjective _).mpr
    let τ := sheafCompose Y.smallEtaleTopology (forget₂ (ModuleCat.{0} R) Ab)
    let res := schemeCoverRestriction V
    have : PreservesColimitsOfSize.{0,0} (schemeCoverRestriction V) := (schemeCoverAdjunction V).leftAdjoint_preservesColimits
    have : Sheaf.IsLocallySurjective m := (Sheaf.isLocallySurjective_iff_epi' (φ := m)).mpr hm
    have : Epi (τ.map m) := (Sheaf.isLocallySurjective_iff_epi' (φ := τ.map m)).mp
      ⟨fun y ↦ Presheaf.imageSieve_mem _ m.hom y⟩
    have : Epi (res.map (τ.map m)) := (schemeCoverRestriction V).map_epi _
    have surj := onto (res.map (τ.map m))
    let W := (ArtinSchreierTwist.sliceEquiv V).inverse.obj (baseObject V.left)
    let e : W.left ≅ V := MorphismProperty.Over.isoMk (Iso.refl _) rfl
    intro y
    obtain ⟨x,hx⟩ := surj (G.obj.map e.hom.op y)
    refine ⟨F.obj.map e.inv.op x,(m.hom.naturality_apply e.inv.op x).trans ?_⟩
    refine (congrArg (G.obj.map e.inv.op) hx).trans ?_
    rw [← Functor.map_comp_apply, ← op_comp, e.inv_hom_id, op_id, Functor.map_id_apply]
  exact Functor.preservesHomology_of_preservesEpis_and_kernels d

include p in
/-- Sections on any finite geometric étale test object are exact for module
coefficients, even when its coordinate ring has nilpotents. -/
theorem finiteObject_sections_exact :
    ((sheafSections Y.smallEtaleTopology (ModuleCat.{0} R)).obj (op V)).PreservesHomology := by
  exact object_sections_exact_of_surjective V (fun m _ ↦ finiteGeometricSections_surjective Ω p m)

variable {X U Z : Scheme.{0}} (j : U ⟶ X) [hj : IsAffineHom j] (i : Z ⟶ X)
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
  {κ : Type} [Field κ] [IsSepClosed κ] (z : Spec (.of κ) ⟶ Z)

include hj in
theorem affine_generic_neighbourhood (W : X.Etale) [IsAffine W.left] :
    IsAffine ((etaleBaseChange j).obj W).left ∧
      topologicalKrullDim ((etaleBaseChange j).obj W).left ≤ topologicalKrullDim U := by
  let B := (etaleBaseChange j).obj W
  have : LocallyQuasiFinite B.hom := EtaleField.etaleQuasiFinite B.hom
  have : IsAffineHom (pullback.fst W.hom j) := MorphismProperty.pullback_fst W.hom j hj
  have : IsAffine ((𝟭 Scheme).obj W.left) := ‹IsAffine W.left›
  exact ⟨isAffine_of_isAffineHom (pullback.fst W.hom j),quasiFinite_dimension_le B.hom⟩

include hj in
/-- The affine Lefschetz vanishing bound in a fixed degree implies the
same bound for every stalk of nearby cycles (SGA 7 I, 4.2(i)). -/
theorem nearby_zero_of_affine_bound (q : ℕ)
    (affine : ∀ W : U.Etale, IsAffine W.left → topologicalKrullDim W.left ≤ topologicalKrullDim U →
      IsZero ((((sheafSections U.smallEtaleTopology (ModuleCat.{0} R)).obj (op W)).rightDerived q).obj
        ((arithmeticPullback j (ModuleCat.{0} R)).obj F))) :
    IsZero ((nearby j i F).homology q) := by
  apply EtaleLinearHom.geometricStalks_conservative.isZero_iff.mpr
  intro x
  apply nearbyStalk_zero_of_affine j i F (EtaleCompactSections.geometricPoint x) q
  intro V
  have : IsAffine V.obj.obj.left := V.property
  obtain ⟨ha,hd⟩ := affine_generic_neighbourhood j V.obj.obj
  exact affine _ ha hd

include hj in
/-- Theorem 4.2(i) in relative dimension zero. This includes a
nonreduced geometric generic fibre finite over Ω. -/
theorem nearby_positive_zero_of_quasiFinite (g : U ⟶ Spec (.of Ω)) [LocallyQuasiFinite g] (q : ℕ) :
    IsZero ((Scheme.pointSmallEtale z).sheafFiber.obj ((nearby j i F).homology (q+1 : ℕ))) := by
  apply nearbyStalk_zero_of_affine j i F z (q+1)
  intro V
  let W := V.obj.obj
  let B := (etaleBaseChange j).obj W
  have : IsAffine W.left := V.property
  have : IsAffine B.left := (affine_generic_neighbourhood j W).1
  have : LocallyQuasiFinite B.hom := EtaleField.etaleQuasiFinite B.hom
  have : IsAffine ((𝟭 Scheme).obj B.left) := ‹IsAffine B.left›
  have : IsAffineHom (B.hom ≫ g) := isAffineHom_of_isAffine _
  have : IsFinite (B.hom ≫ g) := IsFinite.of_locallyQuasiFinite _
  let d := (sheafSections U.smallEtaleTopology (ModuleCat.{0} R)).obj (op B)
  have : d.PreservesHomology := finiteObject_sections_exact B (B.hom ≫ g)
  let I := InjectiveResolution.of ((arithmeticPullback j (ModuleCat.{0} R)).obj F)
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj d (q+1))
  rw [HomologicalComplex.homologyFunctor_obj, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ q (q+1) (q+1+1) (by simp) (by simp)]
  exact (I.exact_succ q).map d

include hj in
/-- The positive-degree vanishing-cycle sheaves themselves vanish for
a zero-dimensional geometric generic fibre. -/
theorem vanishing_positive_zero_of_quasiFinite (g : U ⟶ Spec (.of Ω)) [LocallyQuasiFinite g] (q : ℕ) :
    IsZero ((vanishing j i F).homology (q+1 : ℕ)) := by
  have hz : IsZero ((nearby j i F).homology (q+1 : ℕ)) := by
    apply EtaleLinearHom.geometricStalks_conservative.isZero_iff.mpr
    exact fun x ↦ nearby_positive_zero_of_quasiFinite j i F (EtaleCompactSections.geometricPoint x) g q
  have := positive_comparison j i F (q+1 : ℕ) (by positivity)
  exact hz.of_iso (asIso (HomologicalComplex.homologyMap
    (CochainComplex.mappingCone.inr (specialization j i F)) (q+1 : ℕ))).symm

end DimensionGrowth.EtaleNearbyCycles
