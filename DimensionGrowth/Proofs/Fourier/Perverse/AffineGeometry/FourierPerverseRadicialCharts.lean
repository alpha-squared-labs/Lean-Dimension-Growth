/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseRegularLocus
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceModules
import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Affine.PrimePowerAlg
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.ConnectedRelativeDimension
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import StacksFrontier.AlgebraicGeometry.SerreAffinenessCriterion.ClosedPoints
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.EtaleModuleFunctoriality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.RightDerivedConstantUnitBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurveUnitIso

/-! Ordinary residue sheaves on singular charts which are universally
homeomorphic to a smooth affine variety.  Topological invariance of the
small étale topos (Stacks, Tag 03SI) transports the original derived image. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Λ" => ZMod ℓ
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (Λ) f
local notation "E" T:arg => unitSheaf (X := T) ℓ

/-- Base change of the ordinary higher direct image of the constant residue
sheaf in a commutative square whose two vertical arrows are universal
homeomorphisms. -/
def residueDirectImage_universalHomeomorphism {S X T Y : Scheme.{0}}
    (j : S ⟶ X) (i : T ⟶ Y) (u : X ⟶ Y) (v : S ⟶ T)
    [UniversalHomeomorphism u] [UniversalHomeomorphism v] (w : v ≫ i = j ≫ u)
    (q : ℕ) : (I u).obj (((D i).rightDerived q).obj (E T)) ≅
      ((D j).rightDerived q).obj (E S) := by
  have := etaleModuleDirectImage_isEquivalence_of_universalHomeomorphism (Λ) u
  have := etaleModuleDirectImage_isEquivalence_of_universalHomeomorphism (Λ) v
  have := etaleModuleInverseImage_isEquivalence_of_universalHomeomorphism (Λ) v
  let a : (I v).obj (E T) ≅ E S :=
    (etaleModuleInverseImageConstantIso.{0,0} (Λ) v).app
      (ModuleCat.of (Λ) (ULift.{1} (Λ)))
  let b : (D v).obj (E S) ≅ E T := (D v).mapIso a.symm ≪≫
    ((asIso (etaleModuleInverseImageAdj.{0,0} (Λ) v).unit).app (E T)).symm
  let m := etaleModuleDirectImageComp.{0,0} (Λ) j u _ rfl ≪≫
    (etaleModuleDirectImageComp.{0,0} (Λ) v i _ w.symm).symm
  let e := ((Functor.rightDerivedCompIso (D j) (D u) q).app (E S)).symm ≪≫
    (Functor.rightDerivedIsoOfNatIso m q).app (E S) ≪≫
    Functor.rightDerivedCompIsoOfPreservesInjectiveObjects (D v) (D i) (E S) q ≪≫
    ((D i).rightDerived q).mapIso b
  exact (I u).mapIso e.symm ≪≫ ((asIso (etaleModuleInverseImageAdj.{0,0} (Λ) u).counit).app _)

variable (k : Type) [Field k] [IsAlgClosed k] (hi : IsUnit (ℓ : k))

include hi in
/-- For every nonempty open of a scheme admitting a universal homeomorphism
to an integral smooth affine variety, its ordinary first residue sheaf is
constructible. The source can be singular or nonreduced. -/
theorem firstResidue_of_universalHomeomorphism_to_smoothAffine
    {A : Type} [CommRing A] [IsNoetherianRing A] [IsIntegral (Spec (.of A))]
    (p : Spec (.of A) ⟶ Spec (.of k)) [Smooth p] {X S : Scheme.{0}} [Nonempty S]
    (u : X ⟶ Spec (.of A)) [UniversalHomeomorphism u] (j : S ⟶ X) [IsOpenImmersion j] :
    IsConstructibleEtaleModule (Λ) (((D j).rightDerived 1).obj (E S)) := by
  have hhome : IsHomeomorph u := UniversalHomeomorphism.universally_isHomeomorph
    (f := u) _ _ _ IsPullback.of_id_snd
  let W : (Spec (.of A)).Opens := ⟨u '' Set.range j.base, hhome.isOpenMap _ j.isOpenMap.isOpen_range⟩
  have pre : j.opensRange = u ⁻¹ᵁ W := by
    apply SetLike.coe_injective
    exact (Set.preimage_image_eq (Set.range j.base) hhome.bijective.injective).symm
  let e := j.isoOpensRange ≪≫ X.isoOfEq pre
  let v := e.hom ≫ u ∣_ W
  have ue : UniversalHomeomorphism e.hom := AlgebraicGeometry.universalHomeomorphism_of_isIso _
  have ur : UniversalHomeomorphism (u ∣_ W) :=
    Stacks.Etale.universalHomeomorphism_of_isPullback (isPullback_morphismRestrict u W)
  have : UniversalHomeomorphism v := universalHomeomorphism_comp _ _ ue ur
  have fac : v ≫ W.ι = j ≫ u := by
    simp only [v,Category.assoc,morphismRestrict_ι,e,Iso.trans_hom]
    simp only [Scheme.isoOfEq_hom_ι_assoc,j.isoOpensRange_hom_ι_assoc]
  have ne : (W : Set (Spec (.of A))).Nonempty := (Set.range_nonempty _).image _
  obtain ⟨n,sm⟩ := exists_smoothOfRelativeDimension_of_connectedSpace p
  have main : IsConstructibleEtaleModule (Λ) (((D W.ι).rightDerived 1).obj (E W.toScheme)) := by
    simpa only [Category.comp_id] using
      smoothProperModel_open_firstResidue k ℓ hi p (𝟙 (Spec (.of A))) n W ne
  exact (IsConstructibleEtaleModule (X := X) (Λ)).prop_of_iso
    (residueDirectImage_universalHomeomorphism ℓ j W.ι u v fac 1)
    (isConstructibleEtaleModule_etaleModuleInverseImage (Λ) u _ main)

include hi in
/-- In characteristic p the hypersurface t^p = f over any integral smooth
affine base has constructible ordinary R¹ on every nonempty open.  The
function f, its critical locus, and the boundary are arbitrary. -/
theorem firstResidue_purelyInseparableHypersurface {A : Type} [CommRing A]
    [IsNoetherianRing A] [IsIntegral (Spec (.of A))]
    (p : Spec (.of A) ⟶ Spec (.of k)) [Smooth p]
    (r : ℕ) [Fact r.Prime] [CharP A r] (f : A)
    {S : Scheme.{0}} [Nonempty S]
    (j : S ⟶ Spec (.of (AdjoinRoot ((Polynomial.X : Polynomial A)^r - Polynomial.C f))))
    [IsOpenImmersion j] :
    IsConstructibleEtaleModule (Λ) (((D j).rightDerived 1).obj (E S)) := by
  let B := AdjoinRoot ((Polynomial.X : Polynomial A)^r - Polynomial.C f)
  let u := Spec.algebraMap A B
  have : UniversalHomeomorphism u := by
    have h := universalHomeomorphism_spec_quotient_of_pPower_mul f 0 r (Fact.out : r.Prime)
      (by simp [(Fact.out : r.Prime).ne_zero])
    have ideals : Ideal.span {Polynomial.X^r - Polynomial.C f,
        Polynomial.C (r : A) * Polynomial.X - Polynomial.C 0} =
        Ideal.span {Polynomial.X^r - Polynomial.C f} := by simp
    exact (congrArg (fun J : Ideal (Polynomial A) =>
      UniversalHomeomorphism (Spec.algebraMap A (Polynomial A ⧸ J))) ideals).mp h
  exact firstResidue_of_universalHomeomorphism_to_smoothAffine ℓ k hi p u j

omit [IsAlgClosed k] in
include hi in
/-- The actual ordinary module-valued higher direct images of the constant
residue sheaf commute with smooth base change (Stacks, Tag 0EYU). -/
def smoothBaseChange_residueUnit {X Y S T : Scheme.{0}} (p : X ⟶ Spec (.of k))
    (f : S ⟶ X) [QuasiCompact f] [QuasiSeparated f]
    (u : Y ⟶ X) [Smooth u] (b : T ⟶ S) (h : T ⟶ Y)
    (sq : IsPullback b h f u) (q : ℕ) :
    (I u).obj (((D f).rightDerived q).obj (E S)) ≅
      ((D h).rightDerived q).obj (E T) := by
  let M := AddCommGrpCat.of (ULift.{1} (Λ))
  let F := (constantSheaf S.smallEtaleTopology AddCommGrpCat.{1}).obj M
  let bc := (higherBaseChangeMapAb u f h b sq.flip.w q).app F
  have killed : ℓ • 𝟙 F = 0 := Purity.nsmul_id_constantSheaf
    (Purity.nsmul_id_forget₂_zmod (ModuleCat.of (Λ) (ULift.{1} (Λ))))
  have : IsIso bc := SmoothBaseChange.isIso_higherBaseChangeMapAb_app_of_smooth u h b f sq.flip F
    (fun z a ↦ ⟨ℓ,(Fact.out : ℓ.Prime).pos,by
      exact_mod_cast Purity.isUnit_natCast_globalSections_of_over p hi,
      Purity.nsmul_eq_zero_stalk_of_nsmul_id killed z a⟩) q
  apply (Stacks.ArtinSchreier.etaleModuleForgetZModFullyFaithful Y ℓ).preimageIso
  exact ((etaleModuleForgetInverseImageIso.{0,0} (Λ) u).app _).symm ≪≫
    (etaleAbelianInverseImage.{0,0} u).mapIso (rightDerivedConstantUnitForgetIso f q (Λ)) ≪≫
    ((smallEtalePullbackAbIsoEtaleAbelianInverseImage u).app _).symm ≪≫
    asIso bc ≪≫ (((smallEtalePushforwardAb h).rightDerived q).mapIso ((smallEtalePullbackAbIsoEtaleAbelianInverseImage b).app F ≪≫
      (etaleAbelianInverseImageConstantIso.{0,0} b).app M)) ≪≫
    (rightDerivedConstantUnitForgetIso h q (Λ)).symm

private theorem constructibleResidueModule_of_surjective {X Y : Scheme.{0}}
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (u : Y ⟶ X) [Surjective u] (F : EtaleModules.{0,0} (Λ) X)
    (h : IsConstructibleEtaleModule (Λ) ((I u).obj F)) : IsConstructibleEtaleModule (Λ) F := by
  let B := BigEtaleSite.ofSet ({X,Y} : Set Scheme.{0})
  have hx : B.Contains X := BigEtaleSite.contains_ofSet _ (by simp)
  have hy : B.Contains Y := BigEtaleSite.contains_ofSet _ (by simp)
  let b : B.obj Y hy ⟶ B.obj X hx := B.inclusion.preimage u
  have eq : B.inclusion.map b = u := B.inclusion.map_preimage _
  apply (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (Λ) B hx _).mpr
  apply isConstructibleEtaleModule_of_inverseImage B (Λ) b (by rw [eq]; exact u.surjective)
  rw [eq]
  exact (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (Λ) B hy _).mp h

include hi in
/-- A smooth chart need only meet the whole indicated stratum. If the chart
is universally homeomorphic to a smooth affine variety, constructibility of
the actual first residue on the stratum descends across the chart. -/
theorem firstResidue_restrict_of_smoothRadicialChart
    {X S T Z : Scheme.{0}} [IsNoetherian X] [IsIntegral X] [Nonempty S]
    (p : X ⟶ Spec (.of k)) (j : S ⟶ X) [IsOpenImmersion j]
    (t : T ⟶ X) [Smooth t] [QuasiCompact t] (i : Z ⟶ X) [IsNoetherian Z]
    (hit : ∀ z : Z, i z ∈ Set.range t.base)
    {A : Type} [CommRing A] [IsNoetherianRing A] [IsIntegral (Spec (.of A))]
    (pA : Spec (.of A) ⟶ Spec (.of k)) [Smooth pA]
    (u : T ⟶ Spec (.of A)) [UniversalHomeomorphism u] :
    IsConstructibleEtaleModule (Λ) ((I i).obj (((D j).rightDerived 1).obj (E S))) := by
  let h := pullback.snd j t
  have : IsOpenImmersion h := inferInstanceAs (IsOpenImmersion (pullback.snd j t))
  have nonemptyT : Nonempty T.carrier := by
    have H : IsHomeomorph u := UniversalHomeomorphism.universally_isHomeomorph
      (f := u) _ _ _ IsPullback.of_id_snd
    exact H.bijective.surjective.nonempty
  have ne := nonempty_preirreducible_inter j.isOpenMap.isOpen_range t.isOpenMap.isOpen_range
    (Set.range_nonempty _) (Set.range_nonempty _)
  obtain ⟨_,⟨s,rfl⟩,r,eq⟩ := ne
  obtain ⟨v,-⟩ := Scheme.Pullback.exists_preimage_pullback (f:=j) (g:=t) s r eq.symm
  have : Nonempty (pullback j t).carrier := ⟨v⟩
  have : TopologicalSpace.NoetherianSpace S := j.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have hj : QuasiCompact j := quasiCompact_of_noetherianSpace_source j
  have : IsSeparated j := IsSeparated.isSeparated_of_mono _
  have : QuasiSeparated j := IsSeparated.instQuasiSeparated _
  let F := ((D j).rightDerived 1).obj (E S)
  have ct : IsConstructibleEtaleModule (Λ) ((I t).obj F) :=
    (IsConstructibleEtaleModule (X:=T) (Λ)).prop_of_iso
      (smoothBaseChange_residueUnit ℓ k hi p j t _ _ (IsPullback.of_hasPullback _ _) 1).symm
      (firstResidue_of_universalHomeomorphism_to_smoothAffine ℓ k hi pA u h)
  let a := pullback.fst i t
  let b := pullback.snd i t
  have : Surjective a := ⟨fun z ↦ by
    change z ∈ Set.range (pullback.fst i t)
    rw [Scheme.Pullback.range_fst]
    exact hit z⟩
  have : LocallyOfFiniteType a := inferInstanceAs (LocallyOfFiniteType (pullback.fst i t))
  have : QuasiCompact a := inferInstanceAs (QuasiCompact (pullback.fst i t))
  have : IsLocallyNoetherian Z := IsNoetherian.toIsLocallyNoetherian
  have : IsLocallyNoetherian (pullback i t) := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace (pullback i t).carrier := QuasiCompact.compactSpace_of_compactSpace a
  apply constructibleResidueModule_of_surjective ℓ a
  let C := IsConstructibleEtaleModule (X:=pullback i t) (Λ)
  apply C.prop_of_iso ((etaleModuleInverseImageCompIso.{0,0} (Λ) a i).app F)
  change C ((I (pullback.fst i t ≫ i)).obj F)
  rw [pullback.condition]
  exact C.prop_of_iso ((etaleModuleInverseImageCompIso.{0,0} (Λ) b t).app F).symm
    (isConstructibleEtaleModule_etaleModuleInverseImage (Λ) b _ ct)

include hi in
/-- The smooth charts may vary at the closed points of a Noetherian stratum.
They can have different relative dimensions and different smooth affine targets. -/
theorem firstResidue_restrict_of_closedPointRadicialCharts
    {X S Z : Scheme.{0}} [IsNoetherian X] [IsIntegral X] [Nonempty S]
    (p : X ⟶ Spec (.of k)) (j : S ⟶ X) [IsOpenImmersion j]
    (i : Z ⟶ X) [IsNoetherian Z] {J : Type} (T : J → Scheme.{0})
    (t : ∀ l, T l ⟶ X) [∀ l, Smooth (t l)] [∀ l, QuasiCompact (t l)]
    (hit : ∀ z : Z, IsClosed ({z} : Set Z) → ∃ l, i z ∈ Set.range (t l).base)
    (A : J → CommRingCat.{0}) [∀ l, IsNoetherianRing (A l)] [∀ l, IsIntegral (Spec (A l))]
    (pA : ∀ l, Spec (A l) ⟶ Spec (.of k)) [∀ l, Smooth (pA l)]
    (u : ∀ l, T l ⟶ Spec (A l)) [∀ l, UniversalHomeomorphism (u l)] :
    IsConstructibleEtaleModule (Λ) ((I i).obj (((D j).rightDerived 1).obj (E S))) := by
  let W (l : J) : Z.Opens :=
    ⟨i ⁻¹' Set.range (t l).base, (t l).isOpenMap.isOpen_range.preimage i.continuous⟩
  have cover : ⋃ l, Set.range (W l).ι.base = Set.univ := Set.eq_univ_of_forall fun z ↦ by
    obtain ⟨y,mem,cy⟩ := Stacks.SerreAffinenessCriterion.exists_isClosed_singleton_mem
      (isClosed_closure (s:=({z} : Set Z))) ⟨z,subset_closure rfl⟩
    obtain ⟨l,meet⟩ := hit y cy
    apply Set.mem_iUnion.mpr
    refine ⟨l,?_⟩
    rw [Scheme.Opens.range_ι]
    exact (specializes_iff_mem_closure.mpr mem).mem_open (W l).isOpen meet
  let F := ((D j).rightDerived 1).obj (E S)
  apply (isConstructibleEtaleModule_iff_forall_etaleModuleRestriction (Λ) _ _
    (fun l ↦ (W l).ι) cover).mpr
  intro l
  have : IsLocallyNoetherian Z := IsNoetherian.toIsLocallyNoetherian
  have : IsLocallyNoetherian (W l).toScheme := isLocallyNoetherian_of_isOpenImmersion (W l).ι
  have : CompactSpace (W l).toScheme := isCompact_iff_compactSpace.mp
    (TopologicalSpace.NoetherianSpace.isCompact _)
  have : IsNoetherian (W l).toScheme := ⟨⟩
  let C := IsConstructibleEtaleModule (X:=(W l).toScheme) (Λ)
  apply C.prop_of_iso ((etaleModuleInverseImageRestrictionIso.{0,0} (Λ) (W l).ι).app _)
  apply C.prop_of_iso ((etaleModuleInverseImageCompIso.{0,0} (Λ) (W l).ι i).app F)
  exact firstResidue_restrict_of_smoothRadicialChart ℓ k hi p j (t l) ((W l).ι ≫ i)
    (fun z ↦ z.property) (pA l) (u l)

end DimensionGrowth.Fourier
