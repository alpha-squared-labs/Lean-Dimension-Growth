/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteGeometricSection
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierFiniteSupport
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteCoverDirectImage
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import TauCeti.CategoryTheory.Sites.GlobalSections

/-! Exactness of global sections on an arbitrary finite geometric fibre for small étale abelian sheaves. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v
local notation "Ab" => AddCommGrpCat.{0}
variable {Y : Scheme.{0}} {I : Type} (V : I → Y.Etale)

noncomputable def etaleDisjointUnion : Y.Etale :=
  let h := Sigma.desc fun i ↦ (V i).hom
  have : Etale h := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun i ↦ (V i).prop)
  Scheme.Etale.mk h

noncomputable def etaleDisjointInclusion (i : I) : V i ⟶ etaleDisjointUnion V :=
  MorphismProperty.Over.homMk (Sigma.ι (fun j ↦ (V j).left) i) (Sigma.ι_comp_desc ..)

private theorem union_cover : (⋃ i, Set.range (etaleDisjointInclusion V i).left) = Set.univ := by
  ext x
  exact iff_true_intro (Set.mem_iUnion.mpr ((sigmaOpenCover (fun i ↦ (V i).left)).exists_eq x))

private theorem union_disjoint : Pairwise fun i j ↦ Disjoint (Set.range (etaleDisjointInclusion V i).left)
    (Set.range (etaleDisjointInclusion V j).left) := by
  intro i j ne
  change Disjoint (Set.range (Sigma.ι (fun i ↦ (V i).left) i)) (Set.range (Sigma.ι (fun i ↦ (V i).left) j))
  simpa only [Scheme.Hom.coe_opensRange] using
    (TopologicalSpace.Opens.coe_disjoint).mpr (AlgebraicGeometry.disjoint_opensRange_sigmaι (fun i ↦ (V i).left) i j ne)

/-- Sections on different sheets of a disjoint union glue without compatibility conditions. -/
theorem etaleDisjointSections_univ (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{v}) (a : ∀ i, F.obj.obj (op (V i))) :
    ∃ t : F.obj.obj (op (etaleDisjointUnion V)), ∀ i, F.obj.map (etaleDisjointInclusion V i).op t = a i := by
  have (i : I) : Mono (etaleDisjointInclusion V i).left := inferInstanceAs (Mono (Sigma.ι (fun j ↦ (V j).left) i))
  let h := Scheme.Etale.isLimitSectionsDisjointCover (etaleDisjointInclusion V) (union_cover V) (union_disjoint V) F
  let p (i : I) := AddCommGrpCat.ofHom ((zmultiplesHom _ (a i)).comp
    (AddEquiv.ulift : ULift.{v} ℤ ≃+ ℤ).toAddMonoidHom)
  let c := Fan.mk (AddCommGrpCat.of (ULift.{v} ℤ)) p
  let e : c.pt := ULift.up (1 : ℤ)
  refine ⟨h.lift c e, fun i ↦ (ConcreteCategory.congr_hom (h.fac c ⟨i⟩) e).trans ?_⟩
  change (1 : ℤ) • a i = a i
  exact one_zsmul _

theorem etaleDisjointSections (F : Sheaf Y.smallEtaleTopology Ab) (a : ∀ i, F.obj.obj (op (V i))) :
    ∃ t : F.obj.obj (op (etaleDisjointUnion V)), ∀ i, F.obj.map (etaleDisjointInclusion V i).op t = a i :=
  etaleDisjointSections_univ V F a

/-- If every surjective étale test object has a section, then a quotient
section over a quasi-compact scheme lifts globally. -/
theorem sections_surjective_of_splitEtale_univ [CompactSpace Y]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{v}]
    [Y.smallEtaleTopology.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (splitCover : ∀ Z : Y.Etale, Function.Surjective Z.hom → ∃ l : Y ⟶ Z.left, l ≫ Z.hom = 𝟙 Y)
    {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{v}} (m : F ⟶ G) [Epi m] :
    Function.Surjective (m.hom.app (op (baseObject Y))) := by
  intro z
  have : Sheaf.IsLocallySurjective m := (Sheaf.isLocallySurjective_iff_epi' (φ := m)).mpr inferInstance
  obtain ⟨s,W,_,mem,cov⟩ := finiteAffineEtaleRefinement (Presheaf.imageSieve m.hom z) (Presheaf.imageSieve_mem _ m.hom z)
  choose a ha using mem
  let Z := etaleDisjointUnion W
  let inc := etaleDisjointInclusion W
  obtain ⟨t, ht⟩ := etaleDisjointSections_univ W F a
  have cover : Function.Surjective Z.hom := by
    intro x
    obtain ⟨i,w,hw⟩ := Set.mem_iUnion.mp ((Scheme.ofArrows_mem_smallEtaleTopology_iff _).mp cov ▸ Set.mem_univ x)
    exact ⟨(inc i).left w, (congrArg (fun h : (W i).left ⟶ Y ↦ h w) (MorphismProperty.Over.w (inc i))).trans hw⟩
  obtain ⟨l,hl⟩ := splitCover Z cover
  let b : baseObject Y ⟶ Z := MorphismProperty.Over.homMk l hl
  have eq : m.hom.app _ t = G.obj.map (toBase Z).op z := by
    let D := Sieve.ofArrows W inc
    have hD := (Scheme.ofArrows_mem_smallEtaleTopology_iff inc).mpr (union_cover W)
    apply G.isSeparated _ D hD
    intro N h hh
    obtain ⟨i,k,rfl⟩ := (Sieve.mem_ofArrows_iff W inc h).mp hh
    rw [op_comp,Functor.map_comp_apply,Functor.map_comp_apply]
    apply congrArg (G.obj.map k.op)
    rw [← m.hom.naturality_apply,ht,← Functor.map_comp_apply,← op_comp,eq_toBase (inc i ≫ toBase Z)]
    exact ha i
  refine ⟨F.obj.map b.op t,?_⟩
  rw [m.hom.naturality_apply,eq,← Functor.map_comp_apply,← op_comp]
  have w : b ≫ toBase Z = 𝟙 (baseObject Y) := (eq_toBase _).trans (eq_toBase _).symm
  rw [w,op_id,G.obj.map_id]
  rfl

theorem sections_surjective_of_splitEtale [CompactSpace Y]
    (splitCover : ∀ Z : Y.Etale, Function.Surjective Z.hom → ∃ l : Y ⟶ Z.left, l ≫ Z.hom = 𝟙 Y)
    {F G : Sheaf Y.smallEtaleTopology Ab} (m : F ⟶ G) [Epi m] :
    Function.Surjective (m.hom.app (op (baseObject Y))) :=
  sections_surjective_of_splitEtale_univ splitCover m

variable (Ω : Type) [Field Ω] [IsSepClosed Ω] (f : Y ⟶ Spec (.of Ω)) [IsFinite f]
include f in
/-- On a finite geometric fibre every global section of the quotient sheaf
lifts to a global section across an epimorphism of small étale abelian sheaves. -/
theorem finiteGeometricSections_surjective_univ
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{v}]
    [Y.smallEtaleTopology.WEqualsLocallyBijective AddCommGrpCat.{v}] {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{v}} (m : F ⟶ G) [Epi m] :
    Function.Surjective (m.hom.app (op (baseObject Y))) := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  exact sections_surjective_of_splitEtale_univ (fun Z ↦ finiteGeometricEtaleSurjection_hasSection Ω f Z.hom) m

include f in
theorem finiteGeometricSections_surjective {F G : Sheaf Y.smallEtaleTopology Ab} (m : F ⟶ G) [Epi m] :
    Function.Surjective (m.hom.app (op (baseObject Y))) :=
  finiteGeometricSections_surjective_univ Ω f m

include f in
/-- Taking global sections on a finite geometric fibre preserves homology of short complexes. -/
theorem finiteGeometricSections_preservesHomology :
    ((sheafSections Y.smallEtaleTopology Ab).obj (op (baseObject Y))).PreservesHomology := by
  let d := (sheafSections Y.smallEtaleTopology Ab).obj (op (baseObject Y))
  have : PreservesFiniteLimits d := inferInstanceAs (PreservesFiniteLimits
    (sheafToPresheaf Y.smallEtaleTopology Ab ⋙ (evaluation Y.Etaleᵒᵖ Ab).obj (op (baseObject Y))))
  have : d.PreservesEpimorphisms := ⟨fun h _ ↦ (AddCommGrpCat.epi_iff_surjective _).mpr
    (finiteGeometricSections_surjective Ω f h)⟩
  exact Functor.preservesHomology_of_preservesEpis_and_kernels d

include f in
/-- Global sections on a finite geometric fibre preserve finite colimits. -/
theorem finiteGeometricSections_preservesFiniteColimits :
    PreservesFiniteColimits ((sheafSections Y.smallEtaleTopology Ab).obj (op (baseObject Y))) := by
  let d := (sheafSections Y.smallEtaleTopology Ab).obj (op (baseObject Y))
  have : d.PreservesHomology := finiteGeometricSections_preservesHomology Ω f
  exact Functor.preservesFiniteColimits_of_preservesHomology d

include f in
/-- All positive right derived functors of global sections vanish on a finite geometric fibre. -/
theorem finiteGeometricSections_positiveDerived (F : Sheaf Y.smallEtaleTopology Ab) (n : ℕ) :
    IsZero ((((sheafSections Y.smallEtaleTopology Ab).obj (op (baseObject Y))).rightDerived (n+1)).obj F) := by
  let d := (sheafSections Y.smallEtaleTopology Ab).obj (op (baseObject Y))
  have : d.PreservesHomology := finiteGeometricSections_preservesHomology Ω f
  let I := InjectiveResolution.of F
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj d (n+1))
  rw [HomologicalComplex.homologyFunctor_obj, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ n (n+1) (n+1+1) (by simp) (by simp)]
  exact (I.exact_succ n).map d

include f in
/-- The ordinary small étale cohomology of a finite geometric fibre vanishes in positive degrees
for every abelian sheaf. -/
theorem finiteGeometricSections_positiveCohomology (F : Sheaf Y.smallEtaleTopology Ab) (n : ℕ) :
    Subsingleton (Sheaf.H.{0} F (n+1)) := by
  let Z := AddCommGrpCat.of (ULift.{0} ℤ)
  let T := (constantSheaf Y.smallEtaleTopology Ab).obj Z
  let d := (sheafSections Y.smallEtaleTopology Ab).obj (op (baseObject Y))
  have : d.PreservesEpimorphisms := ⟨fun h _ ↦ (AddCommGrpCat.epi_iff_surjective _).mpr
    (finiteGeometricSections_surjective Ω f h)⟩
  let ter : IsTerminal (baseObject Y) := IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ h ↦ eq_toBase h)
  have : Projective T := (constantSheafAdj Y.smallEtaleTopology Ab ter).map_projective Z inferInstance
  exact Abelian.Ext.subsingleton_of_projective T F n

end DimensionGrowth.EtaleCompactSections
