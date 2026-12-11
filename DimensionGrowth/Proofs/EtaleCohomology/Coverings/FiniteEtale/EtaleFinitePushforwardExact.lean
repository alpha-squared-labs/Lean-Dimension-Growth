/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteGeometricSectionsExact
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleNormalizationCompactPushforward
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverOrdinaryShapiro
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierPicard

/-! Descent of an étale local lift of a quotient section along a finite
morphism. The geometric input is that a surjective affine étale cover of
the inverse image admits a lift on étale neighbourhoods downstairs. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v
local notation "Ab" => AddCommGrpCat.{0}
variable {Y X : Scheme.{0}}

/-- A quotient section on a quasi-compact étale test object lifts on a
single surjective affine étale test object, including for non-affine covers. -/
theorem etaleLocallySurjective_affineTestLift {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{v}}
    (m : F ⟶ G) (localLift : Sheaf.IsLocallySurjective m)
    (Q : Y.Etale) [CompactSpace Q.left] (z : G.obj.obj (op Q)) :
    ∃ (T : Y.Etale) (p : T ⟶ Q), IsAffine T.left ∧ Function.Surjective p.left ∧
      ∃ t : F.obj.obj (op T), m.hom.app _ t = G.obj.map p.op z := by
  classical
  have cov := (covering_iff (Presheaf.imageSieve m.hom z)).mp (Presheaf.imageSieve_mem _ m.hom z)
  choose V a v lift hit using cov
  choose s hs using lift
  let Z := etaleDisjointUnion V
  let inc := etaleDisjointInclusion V
  let g := Sigma.desc (fun i ↦ (a i).left)
  have over : g ≫ Q.hom = Z.hom := by
    apply Sigma.hom_ext
    intro i
    exact (Sigma.ι_comp_desc_assoc (fun i ↦ (a i).left) i Q.hom).trans
      ((MorphismProperty.Over.w (a i)).trans (MorphismProperty.Over.w (inc i)).symm)
  let h : Z ⟶ Q := MorphismProperty.Over.homMk g over
  have fac (i : Q.left) : inc i ≫ h = a i := MorphismProperty.Over.Hom.ext (Sigma.ι_comp_desc ..)
  have sur : Function.Surjective g := by
    intro i
    exact ⟨(inc i).left (v i),(congrArg (fun u : V i ⟶ Q ↦ u.left (v i)) (fac i)).trans (hit i)⟩
  obtain ⟨t,ht⟩ := etaleDisjointSections_univ V F s
  have eq : m.hom.app _ t = G.obj.map h.op z := by
    let D := Sieve.ofArrows V inc
    have cover : D ∈ Y.smallEtaleTopology Z := (Scheme.ofArrows_mem_smallEtaleTopology_iff inc).mpr
      (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ((sigmaOpenCover (fun i ↦ (V i).left)).exists_eq x))
    apply G.isSeparated _ D cover
    intro N b hb
    obtain ⟨i,k,rfl⟩ := (Sieve.mem_ofArrows_iff V inc b).mp hb
    rw [op_comp,Functor.map_comp_apply,Functor.map_comp_apply]
    apply congrArg (G.obj.map k.op)
    rw [← m.hom.naturality_apply,ht,← Functor.map_comp_apply,← op_comp,fac]
    exact hs i
  have : Etale g := inferInstanceAs (Etale h.left)
  obtain ⟨A,u,hu,surj⟩ := etaleSurjection_affineRefinement g sur
  let T := Scheme.Etale.mk (u ≫ Z.hom)
  let b : T ⟶ Z := MorphismProperty.Over.homMk u rfl
  exact ⟨T,b ≫ h,inferInstanceAs (IsAffine (Spec A)),surj,F.obj.map b.op t,by
    rw [m.hom.naturality_apply,eq,← Functor.map_comp_apply,← op_comp]⟩

/-- Epimorphisms of small abelian sheaves satisfy the affine lifting criterion. -/
theorem etaleEpi_affineTestLift {F G : Sheaf Y.smallEtaleTopology Ab} (m : F ⟶ G) [Epi m]
    (Q : Y.Etale) [CompactSpace Q.left] (z : G.obj.obj (op Q)) :
    ∃ (T : Y.Etale) (p : T ⟶ Q), IsAffine T.left ∧ Function.Surjective p.left ∧
      ∃ t : F.obj.obj (op T), m.hom.app _ t = G.obj.map p.op z :=
  etaleLocallySurjective_affineTestLift m
    ((Sheaf.isLocallySurjective_iff_epi' (φ := m)).mpr inferInstance) Q z

variable (f : Y ⟶ X)
local notation "bc" => etaleBaseChange f
local notation "pf" => (bc).sheafPushforwardContinuous Ab X.smallEtaleTopology Y.smallEtaleTopology

/-- Each affine étale surjection onto the inverse-image test object
acquires a map from a base-changed étale neighbourhood of the given point. -/
def EtaleCoverLiftsAt (W : X.Etale) (w : W.left) : Prop :=
  ∀ (T : Y.Etale) (p : T ⟶ (bc).obj W), IsAffine T.left → Function.Surjective p.left →
    ∃ (N : X.Etale) (u : N ⟶ W), w ∈ Set.range u.left ∧ ∃ l : (bc).obj N ⟶ T, l ≫ p = (bc).map u

/-- It suffices to have the cover-lifting property on an affine basis
near each point of each test object. -/
def HasEtaleCoverLiftNeighborhoods : Prop :=
  ∀ (W : X.Etale) (w : W.left), ∃ (B : X.Etale) (b : B ⟶ W) (v : B.left),
    b.left v = w ∧ IsAffine B.left ∧ EtaleCoverLiftsAt f B v

/-- The geometric finite-cover lifting condition preserves locally surjective
abelian sheaf maps in every coefficient universe. -/
theorem finiteDirectImage_isLocallySurjective [IsFinite f] (lift : HasEtaleCoverLiftNeighborhoods f)
    {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{v}} (m : F ⟶ G) (hm : Sheaf.IsLocallySurjective m) :
    Sheaf.IsLocallySurjective (((bc).sheafPushforwardContinuous
      AddCommGrpCat.{v} X.smallEtaleTopology Y.smallEtaleTopology).map m) := by
  constructor
  intro W z
  apply (covering_iff _).mpr
  intro w
  obtain ⟨B,b,v,hv,aff,localLift⟩ := lift W w
  let Q := (bc).obj B
  have : CompactSpace ((𝟭 Scheme).obj B.left) := inferInstanceAs (CompactSpace B.left)
  have : IsFinite (pullback.fst B.hom f) := inferInstance
  have : CompactSpace Q.left := QuasiCompact.compactSpace_of_compactSpace (pullback.fst B.hom f)
  obtain ⟨T,p,hT,cover,t,ht⟩ := etaleLocallySurjective_affineTestLift m hm Q (G.obj.map ((bc).map b).op z)
  obtain ⟨N,u,⟨n,hn⟩,l,hl⟩ := localLift T p hT cover
  refine ⟨N,u ≫ b,n,⟨F.obj.map l.op t,?_⟩,(congrArg b.left hn).trans hv⟩
  change m.hom.app _ (F.obj.map l.op t) = G.obj.map ((bc).map (u ≫ b)).op z
  rw [m.hom.naturality_apply,ht,← Functor.map_comp_apply,← op_comp,hl,← Functor.map_comp_apply,← op_comp,Functor.map_comp]

theorem finiteDirectImage_preservesEpis [IsFinite f] (lift : HasEtaleCoverLiftNeighborhoods f) :
    (pf).PreservesEpimorphisms where
  preserves m epi := (Sheaf.isLocallySurjective_iff_epi' (φ := (pf).map m)).mp
    (finiteDirectImage_isLocallySurjective f lift m ((Sheaf.isLocallySurjective_iff_epi' (φ := m)).mpr epi))

theorem finiteDirectImage_preservesFiniteColimits [IsFinite f] (lift : HasEtaleCoverLiftNeighborhoods f) :
    PreservesFiniteColimits (pf) := by
  have : (pf).PreservesEpimorphisms := finiteDirectImage_preservesEpis f lift
  have : (pf).IsRightAdjoint := inferInstance
  have : (pf).PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact Functor.preservesFiniteColimits_of_preservesHomology _

/-- Ordinary cohomology of finite direct image in every degree, from the
geometric covering criterion and the exact inverse-image adjunction. -/
def finiteDirectImageCohomology [IsFinite f] (lift : HasEtaleCoverLiftNeighborhoods f)
    (G : Sheaf Y.smallEtaleTopology Ab) (n : ℕ) : Sheaf.H.{0} ((pf).obj G) n ≃+ Sheaf.H.{0} G n := by
  let adj := (bc).sheafAdjunctionContinuous Ab X.smallEtaleTopology Y.smallEtaleTopology
  have : PreservesFiniteColimits (pf) := finiteDirectImage_preservesFiniteColimits f lift
  have : PreservesLimitsOfSize.{0,0} (pf) := adj.rightAdjoint_preservesLimits
  have : PreservesColimitsOfSize.{0,0} (arithmeticPullback f Ab) := adj.leftAdjoint_preservesColimits
  have : PreservesFiniteLimits (arithmeticPullback f Ab) := pullbackAbelianFiniteLimits f
  have : (arithmeticPullback f Ab).Additive := (arithmeticPullback f Ab).additive_of_preserves_binary_products
  have : (pf).Additive := ⟨rfl⟩
  let Z := AddCommGrpCat.of (ULift.{0} ℤ)
  let A := (constantSheaf X.smallEtaleTopology Ab).obj Z
  exact (adj.extEquiv (X := A) (Y := G) (n := n)).symm.trans (coverExtSourceIso (arithmeticPullbackConstant Ab f Z) G n)

end DimensionGrowth.EtaleCompactSections
