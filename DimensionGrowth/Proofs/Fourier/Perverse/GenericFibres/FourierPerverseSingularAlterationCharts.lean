/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseRegularLocus
import all DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseThreeSpaceAlteration
public import Mathlib.RingTheory.Invariant.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.PseudoCoherentFrom
import StacksFrontier.AlgebraicGeometry.SerreAffinenessCriterion.ClosedPoints
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleOpenClosedTriangle
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose

/-! The first residue sheaf on singular subvarieties of the finite normalization.
The regular alteration used to control one affine neighbourhood need not extend
to the other singular points. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable (k : Type) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] (hi : IsUnit (ℓ : k))
local notation "Λ" => ZMod ℓ
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (Λ) f
local notation "E" T:arg => unitSheaf (X := T) ℓ
local notation "V" n:arg => Spec (.of (MvPolynomial (Fin n) k))

/-- The closed embedding reflects constructibility of the original derived
sheaf, in each individual degree. -/
theorem directImage_constructible_of_closedPostcomposition {S X Y : Scheme.{0}} (j : S ⟶ X)
    (i : X ⟶ Y) [IsClosedImmersion i] (q : ℕ) (F : EtaleModules.{0,0} (Λ) S)
    (h : IsConstructibleEtaleModule (Λ) (((D (j ≫ i)).rightDerived q).obj F)) :
    IsConstructibleEtaleModule (Λ) (((D j).rightDerived q).obj F) := by
  let T := ((D j).rightDerived q).obj F
  let e := (Functor.rightDerivedIsoOfNatIso (etaleModuleDirectImageComp.{0,0} (Λ) j i _ rfl) q).symm ≪≫
    Functor.rightDerivedCompIso (D j) (D i) q
  have pushed : IsConstructibleEtaleModule (Λ) ((D i).obj T) :=
    (IsConstructibleEtaleModule (X:=Y) (Λ)).prop_of_iso (e.app F) h
  let ff := etaleModuleDirectImageFullyFaithful.{0,0} (Λ) i
  let _ := ff.full
  let _ := ff.faithful
  exact (IsConstructibleEtaleModule (X:=X) (Λ)).prop_of_iso
    ((asIso (etaleModuleInverseImageAdj.{0,0} (Λ) i).counit).app T)
    (isConstructibleEtaleModule_etaleModuleInverseImage (Λ) i _ pushed)

include hi in
/-- For a normal affine variety admitting a regular alteration, the
ordinary first direct image on the variety itself is constructible for
every dense open. The degree of the alteration is unrestricted. -/
theorem affine_firstResidue_of_regularAlteration {S X : Scheme.{0}} [IsAffine X] [IsNormal X]
    [Nonempty S] (j : S ⟶ X) [IsOpenImmersion j] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] (alt : HasRegularAlteration X) :
    IsConstructibleEtaleModule (Λ) (((D j).rightDerived 1).obj (E S)) := by
  obtain ⟨intX,T,b,⟨pb,db,intT,W,nw,fw⟩,reg⟩ := alt
  have : LocallyOfFiniteType (b ≫ p) := inferInstance
  have : Smooth (b ≫ p) := smooth_of_isRegular_over_perfectField _ reg
  obtain ⟨d,sm⟩ := exists_smoothOfRelativeDimension_of_connectedSpace (b ≫ p)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian X := ⟨⟩
  have : IsIntegral S := isIntegral_of_isOpenImmersion j
  have : IsNormal S := isNormal_of_smooth j
  have : IsLocallyNoetherian S := isLocallyNoetherian_of_isOpenImmersion j
  have : TopologicalSpace.NoetherianSpace S := j.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have : CompactSpace S := inferInstance
  have : IsNoetherian S := ⟨⟩
  obtain ⟨n,c,cc,-⟩ := exists_isClosedImmersion_affineSpace p
  let A := Spec (.of k)
  let a := AffineSpace.reindex (ULift.up : Fin n → ULift.{0} (Fin n)) A
  let a' := AffineSpace.reindex (ULift.down : ULift.{0} (Fin n) → Fin n) A
  have : IsIso a := ⟨⟨a',by apply AffineSpace.hom_ext <;> simp [a,a'],by apply AffineSpace.hom_ext <;> simp [a,a']⟩⟩
  let i := c ≫ a ≫ (AffineSpace.SpecIso (Fin n) (.of k)).hom
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (c ≫ a ≫ _))
  apply directImage_constructible_of_closedPostcomposition ℓ j i 1
  exact finiteModel_open_firstResidue_of_smoothAlteration ℓ k n hi j i b
    ⟨W,Set.nonempty_coe_sort.mp nw,fw⟩ (b ≫ p) d

/-- A regular alteration is only required on an affine neighbourhood of
the indicated point. The chart and alteration may depend on that point. -/
def HasLocalRegularAlteration (X : Scheme.{0}) (x : X) : Prop :=
  ∃ (T : Scheme.{0}) (u : T ⟶ X), IsAffine T ∧ IsOpenImmersion u ∧ x ∈ Set.range u.base ∧ HasRegularAlteration T

omit [IsAlgClosed k] in
/-- A finite quotient of a regular affine domain provides an actual local
alteration. The group action may have stabilizers, including at singular
points, and its order has no restriction. -/
theorem hasLocalRegularAlteration_of_invariantChart {A G : Type} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Group G] [Finite G] [MulSemiringAction G A]
    [SMulCommClass G k A] (reg : IsRegular (Spec (.of A))) {X : Scheme.{0}}
    (u : Spec (.of (FixedPoints.subalgebra k A G)) ⟶ X) [IsOpenImmersion u]
    {x : X} (onChart : x ∈ Set.range u.base) : HasLocalRegularAlteration X x := by
  let B := FixedPoints.subalgebra k A G
  let π := Spec.algebraMap B A
  have : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType k B A
  have : Algebra.IsIntegral B A := Algebra.IsInvariant.isIntegral B A G
  have : Module.Finite B A := Algebra.IsIntegral.finite
  have : IsFinite π := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsDominant π := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap B A)).mpr
    (by
      intro y hy
      have zero : y = 0 := Subtype.ext (show (y : A) = 0 from hy)
      exact zero ▸ Ideal.zero_mem _)⟩
  refine ⟨_,u,inferInstance,inferInstance,onChart,?_,Spec (.of A),π,
    ⟨inferInstance,inferInstance,?_,⊤,?_,inferInstance⟩,reg⟩
  · infer_instance
  · infer_instance
  · exact ⟨⟨⟨⊥,Ideal.isPrime_bot⟩,trivial⟩⟩

/-- On a closed stratum of a quasi-compact scheme, the alteration
neighbourhoods of its closed points already cover all its points. -/
theorem localRegularAlterations_of_closedPoints {X : Scheme.{0}} [CompactSpace X]
    {Z : Set X} (closed : IsClosed Z)
    (charts : ∀ x ∈ Z, IsClosed ({x} : Set X) → HasLocalRegularAlteration X x) :
    ∀ x ∈ Z, HasLocalRegularAlteration X x := by
  intro x hx
  obtain ⟨y,mem,cy⟩ := Stacks.SerreAffinenessCriterion.exists_isClosed_singleton_mem
    (isClosed_closure (s:=({x} : Set X))) ⟨x,subset_closure rfl⟩
  have inZ : y ∈ Z := (closed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hx)) mem
  obtain ⟨T,u,aff,ou,uy,alt⟩ := charts y inZ cy
  exact ⟨T,u,aff,ou,(specializes_iff_mem_closure.mpr mem).mem_open u.isOpenMap.isOpen_range uy,alt⟩

include hi in
/-- The inverse image of the original R¹ on any stratum covered by such
neighbourhoods is constructible, including a curve contained in the
singular locus. -/
theorem firstResidue_restrict_of_localRegularAlterations {S X Z : Scheme.{0}}
    [IsIntegral X] [IsNormal X] [Nonempty S] (j : S ⟶ X) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (i : Z ⟶ X)
    (charts : ∀ z : Z, HasLocalRegularAlteration X (i z)) :
    IsConstructibleEtaleModule (Λ) ((I i).obj (((D j).rightDerived 1).obj (E S))) := by
  classical
  let F := ((D j).rightDerived 1).obj (E S)
  choose T u aff ou cover alt using charts
  let a (z : Z) := pullback.fst i (u z)
  let b (z : Z) := pullback.snd i (u z)
  have ao (z : Z) : IsOpenImmersion (a z) := inferInstanceAs (IsOpenImmersion (pullback.fst i (u z)))
  have acov : ⋃ z, Set.range (a z).base = Set.univ := Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.mpr
    ⟨z,by change z ∈ Set.range (pullback.fst i (u z)); rw [IsOpenImmersion.range_pullbackFst]; exact cover z⟩
  apply (isConstructibleEtaleModule_iff_forall_etaleModuleRestriction (Λ) _ _ a acov).mpr
  intro z
  let v := pullback.snd j (u z)
  have vo : IsOpenImmersion v := inferInstanceAs (IsOpenImmersion (pullback.snd j (u z)))
  have : IsNormal (T z) := isNormal_of_smooth (u z)
  have : Nonempty (T z).carrier := (cover z).elim fun y _ ↦ ⟨y⟩
  have nt := nonempty_preirreducible_inter j.isOpenMap.isOpen_range (u z).isOpenMap.isOpen_range
    (Set.range_nonempty _) (Set.range_nonempty _)
  obtain ⟨_,⟨t,rfl⟩,w⟩ := nt
  have mem : t ∈ Set.range (pullback.fst j (u z)) := by rw [IsOpenImmersion.range_pullbackFst]; exact w
  have : Nonempty (pullback j (u z)).carrier := mem.elim fun y _ ↦ ⟨y⟩
  have h := affine_firstResidue_of_regularAlteration k ℓ hi v (u z ≫ p) (alt z)
  have localF : IsConstructibleEtaleModule (Λ) ((I (u z)).obj F) :=
    (IsConstructibleEtaleModule (X:=T z) (Λ)).prop_of_iso
      (openBaseChange_residueUnit ℓ j (u z) _ _ (IsPullback.of_hasPullback _ _) 1).symm h
  let q := IsConstructibleEtaleModule (X:=pullback i (u z)) (Λ)
  apply q.prop_of_iso ((etaleModuleInverseImageRestrictionIso.{0,0} (Λ) (a z)).app _)
  apply q.prop_of_iso ((etaleModuleInverseImageCompIso.{0,0} (Λ) (a z) i).app F)
  change q ((I (pullback.fst i (u z) ≫ i)).obj F)
  rw [pullback.condition]
  exact q.prop_of_iso ((etaleModuleInverseImageCompIso.{0,0} (Λ) (b z) (u z)).app F).symm
    (isConstructibleEtaleModule_etaleModuleInverseImage (Λ) (b z) _ localF)

include hi in
/-- Three-space at every finite precision only requires regular alteration
charts at the closed singular points of each tested normalization. -/
theorem hasThreeSpacePerverseTruncations_of_localSingularAlterations
    (test : ∀ (g : MvPolynomial (Fin 3) k), g ≠ 0 → ∀ (S : Scheme.{0})
      (v : S ⟶ (Scheme.Opens.toScheme (X:=(V 3)) (PrimeSpectrum.basicOpen g))) [IsFinite v]
      [Etale v] [ConnectedSpace S] (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank v d], ¬ ℓ ∣ d →
      let f := v ≫ Scheme.Opens.ι (X:=(V 3)) (PrimeSpectrum.basicOpen g)
      ∀ x ∈ singularLocus f.normalization, IsClosed ({x} : Set f.normalization) → HasLocalRegularAlteration f.normalization x)
    (a : ℕ) : HasVectorPerverseTruncations k 3 (ZMod (ℓ^(a+1))) := by
  apply hasThreeSpacePerverseTruncations_of_singularCurveRestrictions ℓ k hi _ a
  intro g hg S v _ _ _ d hd nd _ Z i ci red ran _
  let W : (V 3).Opens := PrimeSpectrum.basicOpen g
  let f := v ≫ W.ι
  let p := fourierVectorBase k 3
  have : LocallyOfFiniteType p := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : IsNormal (V 3) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal W.toScheme := isNormal_of_smooth W.ι
  have : IsNormal S := isNormal_of_smooth v
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace v
  have : IsNoetherian S := ⟨⟩
  have : IsIntegral S := Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal
  have : IsNormal f.normalization := isNormal_normalization f (finite_irreducibleComponents_of_isCompact _)
  have : IsFinite f.fromNormalization := isFinite_fromNormalization_of_locallyOfFiniteType_over_field k p (f ≫ p) f rfl
  have : IsOpenImmersion f.toNormalization := (isOpenImmersion_toNormalization_and_isIntegralHom_fromNormalization f).1
  have : IrreducibleSpace f.normalization := irreducibleSpace_of_denseRange f.toNormalization.continuous
    (inferInstance : IsDominant f.toNormalization).denseRange
  have : IsReduced f.normalization := isReduced_of_isNormal _
  have : IsIntegral f.normalization := isIntegral_of_irreducibleSpace_of_isReduced _
  have : CompactSpace f.normalization := QuasiCompact.compactSpace_of_compactSpace f.fromNormalization
  apply firstResidue_restrict_of_localRegularAlterations k ℓ hi f.toNormalization (f.fromNormalization ≫ p) i
  intro z
  apply localRegularAlterations_of_closedPoints (Z:=Set.range i.base) i.isClosedMap.isClosed_range _ _ (Set.mem_range_self z)
  intro x hx cx
  exact test g hg S v d nd x (ran ▸ hx) cx

end DimensionGrowth.Fourier
