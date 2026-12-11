/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleAbelianSliceCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleSkyscraperSliceCech
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCechCompactRefinement
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricCurveBrauer

/-! Higher étale acyclicity of a coproduct of distinct closed point sheaves
on locally Noetherian schemes. Finite affine Čech descent takes place on
each quasi-compact test object, so it applies to the intersections needed
for the induction in cohomological degree. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.CategoryTheory
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] etaleAbelianCoproduct DimensionGrowth.ArtinSchreierTwist.sliceDense
  DimensionGrowth.ArtinSchreierTwist.sliceSheafify DimensionGrowth.EtaleSlice.abelianSliceGrothendieck

variable {X : Scheme.{0}}
local notation "J" => X.smallEtaleTopology
local notation "Ab" => AddCommGrpCat.{0}
/-- Local bijectivity for abelian sheaves passes to the étale slice. -/
theorem sliceAbelianLocallyBijective (T : X.Etale) : ((J).over T).WEqualsLocallyBijective Ab := by
  let E := DimensionGrowth.ArtinSchreierTwist.sliceEquiv T
  have : (E.inverse.sheafPushforwardContinuous Ab T.left.smallEtaleTopology ((J).over T)).IsEquivalence :=
    (E.sheafCongr ((J).over T) T.left.smallEtaleTopology Ab).isEquivalence_functor
  exact .transport _ T.left.smallEtaleTopology E.inverse
    (Functor.IsDenseSubsite.coverPreserving T.left.smallEtaleTopology _ _)
attribute [local instance] sliceAbelianLocallyBijective

section Points
variable {ι Ω : Type} [Field Ω] [IsSepClosed Ω]
  (p : ι → (Spec (.of Ω) ⟶ X)) [∀ i, IsClosedImmersion (p i)] (A : ι → Ab)
  (distinct : Function.Injective fun i ↦ p i default)
local notation "F" => ∐ fun i ↦ (Scheme.pointSmallEtale (p i)).skyscraperSheaf (A i)

include distinct in
/-- An arbitrary sum of closed-point sheaves is acyclic in every positive
degree on every quasi-compact étale object. -/
theorem skyscraperSum_etaleObject_positive [IsLocallyNoetherian X] (n : ℕ) (T : X.Etale)
    [CompactSpace T.left] : Subsingleton ((F).H'.{0} (n+1) T) := by
  classical
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    let B := Over.mk (𝟙 T)
    let ter : IsTerminal B := Over.mkIdTerminal
    let G := (F).over T
    let cmp := DimensionGrowth.EtaleSlice.abelianSliceObjectCohomology T (F) B (n+1)
    suffices h : Subsingleton (G.H'.{0} (n+1) B) from cmp.injective.subsingleton
    apply subsingleton_of_forall_eq 0
    intro x
    let D := Presheaf.equalizerSieve x (0 : (G.cohomologyPresheaf (n+1)).obj (op B))
    have hD : D ∈ (J).over T B := (injectiveResolution G).cohomologyPresheaf_equalizerSieve_zero_mem n x
    obtain ⟨s,U,aff,mem,cov⟩ := etaleObject_finiteAffineRefinement T ((Sieve.overEquiv B) D)
      (((J).mem_over_iff D).mp hD)
    let g (i : s) : U i ⟶ B := Over.homMk (U i).hom (Category.comp_id _)
    have cov' : Sieve.ofArrows U g ∈ (J).over T B := by
      rw [GrothendieckTopology.mem_over_iff,Sieve.overEquiv_ofArrows]
      exact cov
    have top : ((J).over T).CoversTop U :=
      (((J).over T).coversTop_iff_of_isTerminal B ter U).2 ((Sieve.ofArrows_eq_ofObjects ter U g) ▸ cov')
    have qt : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian (Y := X) T.hom
    have compact (m : ℕ) (a : Fin m → s) : CompactSpace (∏ᶜ fun j ↦ U (a j)).left.left :=
      compact_etale_slice_finProduct T m _ (fun j ↦ by have := aff (a j); infer_instance)
    apply cohomologyPresheaf_eq_zero_of_cechExactAt U ter top n
    · intro m a k hk
      let W := ∏ᶜ fun j ↦ U (a j)
      have : CompactSpace W.left.left := compact _ a
      have := ih k hk W.left
      exact (DimensionGrowth.EtaleSlice.abelianSliceObjectCohomology T (F) W (k+1)).symm.injective.subsingleton
    · apply skyscraperSum_cechExact_of_points U p A distinct (Over.forget T) n (compact _)
      intro i
      apply pointSkyscraperOver_cechExact
      intro z
      let P := (Scheme.pointSmallEtale (p i)).over z
      let pt := P.uniqueFiberObj B ter
      obtain ⟨W,f,h,w,_⟩ := P.jointly_surjective _ cov' pt.default
      rw [Sieve.mem_ofArrows_iff] at h
      obtain ⟨j,t,_⟩ := h
      exact ⟨j,⟨P.fiber.map t w⟩⟩
    · intro i
      have hg : ((Sieve.overEquiv B).symm ((Sieve.overEquiv B) D)) (g i) := mem i
      rw [OrderIso.symm_apply_apply] at hg
      rw [ter.hom_ext (ter.from (U i)) (g i)]
      exact hg.trans (map_zero _)
end Points

/-- A sheaf with zero geometric generic stalk on a quasi-compact
geometrically based irreducible curve has no positive étale cohomology. -/
theorem geometricCurveClosedStalks_positive {k : Type} [Field k] [IsAlgClosed k]
    {C : Scheme.{0}} [IrreducibleSpace C] [CompactSpace C]
    (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f] (dim : topologicalKrullDim C ≤ 1)
    (G : Sheaf C.smallEtaleTopology Ab)
    (hz : IsZero ((Scheme.pointSmallEtale (geometricPoint (genericPoint C))).sheafFiber.obj G))
    (n : ℕ) : Subsingleton (Sheaf.H.{0} G (n+1)) := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian f
  let e := geometricCurveClosedStalkIso f dim G hz
  let T := baseObject C
  let ter : IsTerminal T := IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ h ↦ eq_toBase h)
  have : CompactSpace T.left := inferInstanceAs (CompactSpace C)
  let A := fun i ↦ (Scheme.pointSmallEtale (curveClosedPoint f i)).sheafFiber.obj G
  have := skyscraperSum_etaleObject_positive (curveClosedPoint f) A (curveClosedPoint_injective f) n T
  exact (((Sheaf.functorH.{0} C.smallEtaleTopology (n+1)).mapIso e).addCommGroupIsoToAddEquiv.trans
    (((∐ fun i ↦ (Scheme.pointSmallEtale (curveClosedPoint f i)).skyscraperSheaf (A i)).cohomologyPresheafObjIsoH (n+1) ter).symm.addCommGroupIsoToAddEquiv)).injective.subsingleton

end DimensionGrowth.EtaleCompactSections
