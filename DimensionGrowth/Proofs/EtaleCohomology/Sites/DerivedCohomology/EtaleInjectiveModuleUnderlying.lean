/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCechInjectiveModules
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleClosedStalkCohomology

/-! An injective sheaf of modules on a small étale site is acyclic as
an abelian sheaf on every étale object. Restriction to a slice and
positive Čech exactness avoid any flatness hypothesis on the ring. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.CategoryTheory HomologicalComplex
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] DimensionGrowth.ArtinSchreierTwist.sliceDense
  DimensionGrowth.ArtinSchreierTwist.sliceSheafify DimensionGrowth.EtaleSlice.abelianSliceGrothendieck
  sliceAbelianLocallyBijective
variable {X : Scheme.{0}} (R : Type) [CommRing R]
local notation "J" => X.smallEtaleTopology
local notation "M" => ModuleCat.{0} R
local notation "Ab" => AddCommGrpCat.{0}
local notation "Uab" => forget₂ M Ab

private theorem slice_smallCover (T : X.Etale) (D : Sieve T) (cover : D ∈ (J) T) :
    ∃ (U : T.left → Over T), (∀ i, D (U i).hom) ∧
      Sieve.ofArrows (fun i ↦ (U i).left) (fun i ↦ (U i).hom) ∈ (J) T := by
  classical
  choose W g w hg hx using (covering_iff _).mp cover
  refine ⟨fun i ↦ Over.mk (g i),hg,(covering_iff _).mpr ?_⟩
  intro i
  exact ⟨_,_,w i,Sieve.ofArrows_mk _ _ i,hx i⟩

theorem injectiveModuleUnderlying_acyclic (I : Sheaf (J) M) [Injective I] (n : ℕ) (T : X.Etale) :
    Subsingleton (((sheafCompose (J) (Uab)).obj I).H'.{0} (n+1) T) := by
  classical
  let F := (sheafCompose (J) (Uab)).obj I
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    let B := Over.mk (𝟙 T)
    let ter : IsTerminal B := Over.mkIdTerminal
    let G := F.over T
    let cmp := DimensionGrowth.EtaleSlice.abelianSliceObjectCohomology T F B (n+1)
    suffices van : Subsingleton (G.H'.{0} (n+1) B) from cmp.injective.subsingleton
    apply subsingleton_of_forall_eq 0
    intro x
    let D := Presheaf.equalizerSieve x (0 : (G.cohomologyPresheaf (n+1)).obj (op B))
    have hd : D ∈ (J).over T B := (injectiveResolution G).cohomologyPresheaf_equalizerSieve_zero_mem n x
    obtain ⟨U,mem,cov⟩ := slice_smallCover T ((Sieve.overEquiv B) D) (((J).mem_over_iff D).mp hd)
    let g (i : T.left) : U i ⟶ B := Over.homMk (U i).hom (Category.comp_id _)
    have cover : Sieve.ofArrows U g ∈ (J).over T B := by
      rwa [GrothendieckTopology.mem_over_iff,Sieve.overEquiv_ofArrows]
    have top := (((J).over T).coversTop_iff_of_isTerminal B ter U).2 ((Sieve.ofArrows_eq_ofObjects ter U g) ▸ cover)
    apply cohomologyPresheaf_eq_zero_of_cechExactAt U ter top n
    · intro m a k hk
      let W := ∏ᶜ fun j ↦ U (a j)
      have := ih k hk W.left
      exact (DimensionGrowth.EtaleSlice.abelianSliceObjectCohomology T F W (k+1)).symm.injective.subsingleton
    · let A := ((J).overPullback M T).obj I
      have : ((J).overPullback M T).PreservesInjectiveObjects := DimensionGrowth.EtaleSlice.restriction_preservesInjectives T R (J)
      have h := DimensionGrowth.EtaleCech.exactAt_cechComplexFunctor_obj_obj_of_injective R U A n
      exact (exactAt_iff_of_quasiIsoAt ((cechComplexFunctorMapIso U (Uab)).app A.obj).hom (n+1)).1 (h.map (Uab))
    · intro i
      have hg : ((Sieve.overEquiv B).symm ((Sieve.overEquiv B) D)) (g i) := mem i
      rw [OrderIso.symm_apply_apply] at hg
      rw [ter.hom_ext (ter.from (U i)) (g i)]
      exact hg.trans (map_zero _)

end DimensionGrowth.EtaleCompactSections
