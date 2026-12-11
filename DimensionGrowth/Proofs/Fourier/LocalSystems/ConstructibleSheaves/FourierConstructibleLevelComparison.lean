/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierLisseLevelComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageFamilyVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LocallyConstantTensor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.ConstructibleBigSiteIndependence
import StacksFrontier.Topology.Noetherian.LocallyConnected
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowTruncation

/-! Finiteness of morphisms of constructible sheaves on a Noetherian space,
and gluing of levelwise Fourier comparisons for complexes with one cohomology sheaf. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology TopologicalSpace
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 500000

variable (A : Type) [CommRing A] [Finite A]
local notation "I" f:arg => etaleModuleInverseImage.{0,0} A f

omit [Finite A] in
private theorem finiteHom_of_restrictions {X : Scheme.{0}} {J : Type} [Finite J]
    {T : J → Scheme.{0}} (g : ∀ j, T j ⟶ X) (cover : ⋃ j, Set.range (g j).base = Set.univ)
    (F G : EtaleModules.{0,0} A X) (fin : ∀ j, Finite ((I (g j)).obj F ⟶ (I (g j)).obj G)) :
    Finite (F ⟶ G) := by
  apply Finite.of_injective (fun f : F ⟶ G ↦ fun j ↦ (I (g j)).map f)
  intro f h eq
  let d := f - h
  have : IsIso (kernel.ι d) := isIso_of_isIso_etaleModuleInverseImage_family A g cover _ fun j ↦ by
    let P := I (g j)
    have : PreservesFiniteLimits P := etaleModuleInverseImage_preservesFiniteLimits A (g j)
    have : IsIso (kernel.ι (P.map d)) := kernel.ι_of_zero (by
      change P.map (f-h) = 0
      rw [Functor.map_sub,sub_eq_zero]
      exact congrFun eq j)
    rw [← kernelComparison_comp_ι d P]
    infer_instance
  apply sub_eq_zero.mp
  change d = 0
  rw [← cancel_epi (kernel.ι d),kernel.condition,comp_zero]

private theorem finiteHom_of_lisseNoetherian {X : Scheme.{0}} [NoetherianSpace X]
    (F G : EtaleModules.{0,0} A X)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant A X.smallEtaleTopology F)
    (hG : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant A X.smallEtaleTopology G) :
    Finite (F ⟶ G) := by
  have := NoetherianSpace.finite_connectedComponents X
  choose pt hpt using (ConnectedComponents.surjective_coe (α := X))
  let O (c : _root_.ConnectedComponents X) : X.Opens :=
    ⟨connectedComponent (pt c), (isClopen_connectedComponent_of_finite_connectedComponents _).2⟩
  refine finiteHom_of_restrictions A (fun c ↦ (O c).ι) ?_ F G ?_
  · apply Set.eq_univ_of_forall
    intro x
    refine Set.mem_iUnion.mpr ⟨ConnectedComponents.mk x,?_⟩
    rw [Scheme.Opens.range_ι]
    exact ConnectedComponents.coe_eq_coe'.mp (hpt _).symm
  · intro c
    have : ConnectedSpace (O c).toScheme := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    exact finite_hom_of_lisseModules A _ _ (isLocallyConstantWith_inverseImage A _ (O c).ι hF)
      (isLocallyConstantWith_inverseImage A _ (O c).ι hG)

/-- A constructible sheaf of finite modules on a Noetherian affine scheme
has finitely many endomorphisms. Restriction to the connected components of
the finitely many constructible strata determines a morphism. -/
private theorem finiteEnd_constructibleModule_of_affine {X : Scheme.{0}} [IsAffine X] [NoetherianSpace X]
    (F : EtaleModules.{0,0} A X) (hF : IsConstructibleEtaleModule A F) : Finite (F ⟶ F) := by
  let B := BigEtaleSite.containing X
  obtain ⟨s,loc⟩ := hF ⟨⊤,isAffineOpen_top X⟩
  let g (i : Fin s.n) : (s.piece i).obj ⟶ X := B.inclusion.map (s.inclusion i)
  refine finiteHom_of_restrictions A g s.covers.symm F F fun i ↦ ?_
  have : IsImmersion (g i) := s.isImmersion i
  have : NoetherianSpace (s.piece i).obj := (g i).isEmbedding.noetherianSpace
  have h := (isFiniteTypeLocallyConstant_sheafPullback_etaleModuleToBoundedSite_iff A B
    (s.inclusion i) F).mp (loc i)
  exact finiteHom_of_lisseNoetherian A _ _ h h

/-- Constructible sheaves on a Noetherian affine scheme with finite
coefficients have finite Hom sets. -/
private theorem finiteHom_constructibleModules_of_affine {X : Scheme.{0}} [IsAffine X] [NoetherianSpace X]
    (F G : EtaleModules.{0,0} A X) (hF : IsConstructibleEtaleModule A F)
    (hG : IsConstructibleEtaleModule A G) : Finite (F ⟶ G) := by
  have := finiteEnd_constructibleModule_of_affine A (F ⊞ G) ((IsConstructibleEtaleModule A).prop_biprod hF hG)
  apply Finite.of_injective (fun f : F ⟶ G ↦ biprod.fst ≫ f ≫ biprod.inr : _ → (F ⊞ G ⟶ F ⊞ G))
  intro f g eq
  simpa using congrArg (fun a : F ⊞ G ⟶ F ⊞ G ↦ biprod.inl ≫ a ≫ biprod.snd) eq

/-- Morphisms of constructible sheaves of finite modules form a finite set
on every scheme with Noetherian underlying space, by constructible stratification
(Stacks Project, Tag 03RW) and finite monodromy (Tag 0DV5). -/
theorem finiteHom_constructibleModules {X : Scheme.{0}} [NoetherianSpace X]
    (F G : EtaleModules.{0,0} A X) (hF : IsConstructibleEtaleModule A F)
    (hG : IsConstructibleEtaleModule A G) : Finite (F ⟶ G) := by
  let U := X.affineCover.finiteSubcover
  refine finiteHom_of_restrictions A U.f U.iUnion_range F G fun i ↦ ?_
  have : IsAffine (U.X i) := by rw [X.affineCover.finiteSubcover_X]; apply Scheme.isAffine_affineCover
  have : NoetherianSpace (U.X i) := (U.f i).isOpenEmbedding.isEmbedding.noetherianSpace
  exact finiteHom_constructibleModules_of_affine A _ _
    (isConstructibleEtaleModule_etaleModuleInverseImage A (U.f i) F hF)
    (isConstructibleEtaleModule_etaleModuleInverseImage A (U.f i) G hG)

/-- A constructible complex whose ordinary cohomology is concentrated in
degree `i` has finitely many endomorphisms. -/
theorem finiteEnd_of_concentratedConstructible {X : Scheme.{0}} [NoetherianSpace X]
    (Y : DerivedCategory.Plus (EtaleModules.{0,0} A X)) (i : ℤ) (ge : Y.IsGE i) (le : Y.IsLE i)
    (cons : IsConstructibleEtaleModule A ((DerivedCategory.Plus.homologyFunctor _ i).obj Y)) :
    Finite (Y ⟶ Y) := by
  let S := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} A X) i
  obtain ⟨F,⟨e⟩⟩ := DerivedCategory.Plus.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y i
  have hF := (IsConstructibleEtaleModule A).prop_of_iso
    ((DerivedCategory.Plus.homologyFunctor _ i).mapIso e ≪≫
      (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := EtaleModules.{0,0} A X) i).app F) cons
  have := finiteHom_constructibleModules A F F hF hF
  have : Finite (S.obj F ⟶ S.obj F) := Finite.of_surjective S.map S.map_surjective
  exact Finite.of_equiv _ (Iso.homCongr e e).symm

variable (k : Type) [Field k] [Fintype k] (m : ℕ) (B : BigEtaleSite.{0})
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "P" => boundedUniversalOrderSystems k m ι ψ
local notation "R" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "Q" => (binaryDenominators (P).FullSubcategory).Q
local notation "T" n:arg => boundedConstructibleVectorTransform k m (R n)
  (originalOrderCharacter ι ψ n) B (fourierOriginLift k) j
local notation "S" => sharedRationalOrderEquivalence m ι ψ nt

/-- Independent finite-level Fourier isomorphisms yield a shared rational
isomorphism whenever, at each precision, either lattice has ordinary
cohomology in a single degree. The degree may depend on the precision. -/
theorem nonempty_commonOrderFourierIso_of_concentratedLevels (X Y : (P).FullSubcategory)
    (conc : ∀ n, ∃ i : ℤ, ((X.obj.level n).obj.IsGE i ∧ (X.obj.level n).obj.IsLE i) ∨
      ((Y.obj.level n).obj.IsGE i ∧ (Y.obj.level n).obj.IsLE i))
    (compare : ∀ n, Nonempty (Y.obj.level n ≅ (T n).obj (X.obj.level n))) :
    Nonempty ((S).functor.obj ((Q).obj Y) ≅
      (commonOrderFourierEquivalence k m ι B j ψ odd nt).functor.obj ((S).functor.obj ((Q).obj X))) := by
  apply nonempty_commonOrderFourierIso_of_finiteLevels k m B ι ψ j odd nt X Y _ compare
  intro n
  let C := vectorBoundedConstructible k m (R n)
  obtain ⟨i,c⟩ := conc n
  have fin (Z : C.FullSubcategory) (h : Z.obj.IsGE i ∧ Z.obj.IsLE i) : Finite (Z ⟶ Z) := by
    have : Finite (C.ι.obj Z ⟶ C.ι.obj Z) :=
      finiteEnd_of_concentratedConstructible (R n) Z.obj i h.1 h.2 (Z.property.2 i)
    exact Finite.of_injective C.ι.map C.ι.map_injective
  let e := (compare n).some
  have : Finite (Y.obj.level n ⟶ Y.obj.level n) := by
    rcases c with hx | hy
    · have := fin (X.obj.level n) hx
      have := originalOrderVectorTransform_isEquivalence k m B j ι ψ odd nt n
      have : Finite ((T n).obj (X.obj.level n) ⟶ (T n).obj (X.obj.level n)) :=
        Finite.of_surjective (T n).map (T n).map_surjective
      exact Finite.of_equiv _ (Iso.homCongr e e).symm
    · exact fin _ hy
  have : Finite (Y.obj.level n ⟶ (T n).obj (X.obj.level n)) :=
    Finite.of_equiv _ (Iso.homCongr (Iso.refl _) e)
  exact Finite.of_injective Iso.hom (fun _ _ eq ↦ Iso.ext eq)

end DimensionGrowth.Fourier
