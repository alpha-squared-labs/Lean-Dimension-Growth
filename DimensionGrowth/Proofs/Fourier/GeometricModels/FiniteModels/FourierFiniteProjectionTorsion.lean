/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCechCompactRefinement

/-! Local torsion in the coefficient universe used for étale cohomological
dimension.  On a quasi-compact étale object a finite subcover gives a single
annihilator for each section. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{1}
variable {Y X : Scheme.{0}}

/-- A locally torsion section on a quasi-compact étale object has finite order. -/
theorem fourierTorsionSection_annihilator (F : Sheaf Y.smallEtaleTopology Ab)
    (torsion : Stacks.Torsion.torsionSheafProperty Y.smallEtaleTopology F)
    (W : Y.Etale) [CompactSpace W.left] (x : F.obj.obj (op W)) :
    ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  classical
  obtain ⟨R,cover,kill⟩ := torsion W x
  obtain ⟨s,V,_,mem,cov⟩ := etaleObject_finiteAffineRefinement W R cover
  choose n pos ann using fun i ↦ kill (V i).left (V i).hom (mem i)
  let N := ∏ i : s, n i
  refine ⟨N,Finset.prod_pos (fun i _ ↦ pos i),?_⟩
  apply F.isSeparated _ _ cov
  intro T a ha
  obtain ⟨i,g,rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp ha
  have hi : n i ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨m,hm⟩ := hi
  simp only [op_comp,Functor.map_comp_apply,map_nsmul,map_zero]
  have hi' : N • F.obj.map (V i).hom.op x = 0 := by
    rw [hm,Nat.mul_comm,mul_smul,ann i,smul_zero]
  simpa using congrArg (F.obj.map g.op) hi'

/-- Direct image under a quasi-compact morphism preserves torsion on the
small étale sites. In particular this applies to every finite projection. -/
theorem fourierTorsion_directImage (f : Y ⟶ X) [QuasiCompact f]
    (F : Sheaf Y.smallEtaleTopology Ab)
    (torsion : Stacks.Torsion.torsionSheafProperty Y.smallEtaleTopology F) :
    Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology
      (((etaleBaseChange f).sheafPushforwardContinuous Ab X.smallEtaleTopology Y.smallEtaleTopology).obj F) := by
  intro W x
  let V (i : W.left.affineCover.I₀) := Scheme.Etale.mk (W.left.affineCover.f i ≫ W.hom)
  let g (i : W.left.affineCover.I₀) : V i ⟶ W := MorphismProperty.Over.homMk (W.left.affineCover.f i)
  let S := Sieve.ofArrows V g
  have cov : S ∈ X.smallEtaleTopology W := by
    apply (covering_iff _).mpr
    intro w
    obtain ⟨v,hv⟩ := W.left.affineCover.covers w
    exact ⟨_,_,v,Sieve.ofArrows_mk V g _,hv⟩
  refine ⟨S,cov,?_⟩
  intro T a ha
  obtain ⟨i,b,rfl⟩ := (Sieve.mem_ofArrows_iff V g a).mp ha
  have : CompactSpace ((𝟭 Scheme).obj (V i).left) :=
    inferInstanceAs (CompactSpace (W.left.affineCover.X i))
  have : CompactSpace ((etaleBaseChange f).obj (V i)).left :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (V i).hom f)
  obtain ⟨n,pos,ann⟩ := fourierTorsionSection_annihilator F torsion
    ((etaleBaseChange f).obj (V i)) (F.obj.map ((etaleBaseChange f).map (g i)).op x)
  refine ⟨n,pos,?_⟩
  change n • F.obj.map ((etaleBaseChange f).map (b ≫ g i)).op x = 0
  simpa only [Functor.map_comp,op_comp,Functor.map_comp_apply,ConcreteCategory.comp_apply,map_nsmul,map_zero] using
    congrArg (F.obj.map ((etaleBaseChange f).map b).op) ann

end DimensionGrowth
