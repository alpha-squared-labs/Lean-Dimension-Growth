/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.Perverse.CurvesAndSurfaces.FourierPerverseCurveDevissage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafEffacementCriterion
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafExact
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageNoPunctualSections
import StacksFrontier.Homology.DerivedIndexing.Basic
import StacksFrontier.AlgebraicGeometry.ContinuousCohomology.RingInvariants
import Mathlib.CategoryTheory.Simple

/-! Reduction of first direct-image finiteness to simple finite monodromy
modules, by length in the actual geometrically connected open. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.GroupCohomology
namespace DimensionGrowth.Fourier
universe w
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An exact faithful finite-module fibre bounds the length: every proper
nonzero subobject and its quotient have strictly smaller cardinal. -/
theorem finiteModuleFibre_induction {C : Type*} [Category* C] [Abelian C]
    {Λ : Type*} [Ring Λ] (F : C ⥤ ModuleCat.{w} Λ) [F.Faithful]
    [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] (fin : ∀ X, Finite (F.obj X))
    (P : ObjectProperty C) (zero : ∀ X, IsZero X → P X) (simple : ∀ X, Simple X → P X)
    (extn : ∀ A : ShortComplex C, A.ShortExact → P A.X₁ → P A.X₃ → P A.X₂) (X : C) :
    P X := by
  classical
  have all (n : ℕ) : ∀ Y : C, Nat.card (F.obj Y) = n → P Y := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Y eqn
      by_cases z : IsZero Y
      · exact zero Y z
      by_cases sim : Simple Y
      · exact simple Y sim
      have ex : ∃ (A : C) (i : A ⟶ Y), Mono i ∧ i ≠ 0 ∧ ¬IsIso i := by
        by_contra! h
        apply sim
        constructor
        intro A i mi
        constructor
        · intro hi eq0
          apply z
          apply (IsZero.iff_id_eq_zero _).2
          rw [← cancel_epi i,Category.comp_id,comp_zero,eq0]
        · exact h A i mi
      obtain ⟨A,i,mi,ni,proper⟩ := ex
      let q := cokernel.π i
      let seq := ShortComplex.mk i q (cokernel.condition i)
      have hs : seq.ShortExact := ⟨ShortComplex.exact_cokernel _⟩
      let l := F.map i
      let r := F.map q
      have li : Function.Injective l := (ModuleCat.mono_iff_injective l).mp inferInstance
      have rs : Function.Surjective r := (ModuleCat.epi_iff_surjective r).mp inferInstance
      have ln : ¬Function.Surjective l := by
        intro h
        apply proper
        have : Epi i := F.epi_of_epi_map ((ModuleCat.epi_iff_surjective l).mpr h)
        exact isIso_of_mono_of_epi i
      have rn : ¬Function.Injective r := by
        intro h
        have : Mono q := F.mono_of_mono_map ((ModuleCat.mono_iff_injective r).mpr h)
        exact ni ((cancel_mono q).1 (by simp [q]))
      let (T : C) : Fintype (F.obj T) := @Fintype.ofFinite _ (fin T)
      apply extn seq hs
      · apply ih (Nat.card (F.obj A)) _ A rfl
        rw [←eqn,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_injective_not_surjective l li ln
      · apply ih (Nat.card (F.obj (cokernel i))) _ _ rfl
        rw [←eqn,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_surjective_not_injective r rs rn
  exact all _ X rfl

attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections

/-- Finiteness of an ordinary degree of direct image is detected on
simple continuous monodromy modules on each connected source. -/
theorem directImage_lisse_of_simpleMonodromy (Λ : Type) [CommRing Λ] [Finite Λ]
    (B : BigEtaleSite.{0}) (X : B.Scheme) [ConnectedSpace X.obj] (x : GeometricPoint X.obj)
    {Y : Scheme.{0}} [IsNoetherian Y] (f : X.obj ⟶ Y) (q : ℕ)
    (simple : ∀ N : FiniteTypeContinuousModule.{0,1,1} Λ (EtaleFundamentalGroup X.obj x),
      Simple N → IsConstructibleEtaleModule Λ (((etaleModuleDirectImage.{0,0} Λ f).rightDerived q).obj
        ((representationSheaf B X x Λ).obj N)))
    (L : EtaleModules.{0,0} Λ X.obj)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ X.obj.smallEtaleTopology L) :
    IsConstructibleEtaleModule Λ (((etaleModuleDirectImage.{0,0} Λ f).rightDerived q).obj L) := by
  let G := EtaleFundamentalGroup X.obj x
  let F := finiteTypeContinuousModuleι.{0,1,1} Λ G ⋙ Stacks.Injectives.continuousModuleUnderlying.{0,1,1} Λ G
  have : PreservesFiniteLimits (finiteTypeContinuousModuleι.{0,1,1} Λ G) := preservesFiniteLimits_finiteTypeContinuousModuleι _ _
  have : PreservesFiniteColimits (finiteTypeContinuousModuleι.{0,1,1} Λ G) := preservesFiniteColimits_finiteTypeContinuousModuleι _ _
  have : PreservesFiniteLimits (Stacks.Injectives.continuousModuleUnderlying.{0,1,1} Λ G) := preservesFiniteLimits_continuousModuleToModuleCat _ _
  have : PreservesFiniteColimits (Stacks.Injectives.continuousModuleUnderlying.{0,1,1} Λ G) := preservesFiniteColimits_continuousModuleToModuleCat _ _
  have hf (N : FiniteTypeContinuousModule.{0,1,1} Λ G) : Finite (F.obj N) := by
    have : Module.Finite Λ N.obj.obj.obj.V := N.property
    change Finite N.obj.obj.obj.V
    exact Module.finite_of_finite Λ
  let J := representationSheaf B X x Λ
  have : PreservesFiniteLimits J := preservesFiniteLimits_representationSheaf B X x Λ
  have : PreservesFiniteColimits J := preservesFiniteColimits_representationSheaf B X x Λ
  let D := etaleModuleDirectImage.{0,0} Λ f
  let δ := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives D
  have : (D.rightDerived q).Additive := δ.additive q
  let C := IsConstructibleEtaleModule (X := Y) Λ
  have : C.IsSerreClass := constructibleSerre Λ Y
  let T := finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite B X x Λ
  let L₀ : (ObjectProperty.FullSubcategory (fun A ↦ Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ X.obj.smallEtaleTopology A)) := ⟨L,loc⟩
  let N := T.functor.obj L₀
  let e : J.obj N ≅ L := (representationSheafIsoFiniteTypeLocallyConstant B X x Λ).app N ≪≫
    (ObjectProperty.ι _).mapIso (T.unitIso.app L₀).symm
  apply C.prop_of_iso ((D.rightDerived q).mapIso e)
  apply finiteModuleFibre_induction F hf (fun A ↦ C ((D.rightDerived q).obj (J.obj A))) _ simple _ N
  · intro A z
    exact C.prop_of_isZero ((D.rightDerived q).map_isZero (J.map_isZero z))
  · intro A seq left right
    exact C.prop_X₂_of_exact (δ.exact_map (seq.map_of_exact J) q) left right

/-- An equivalence for the ordinary direct-image finiteness test on a
connected source, keeping the same target, cohomological degree and ring. -/
theorem directImage_lisse_iff_simpleMonodromy (Λ : Type) [CommRing Λ] [Finite Λ]
    (B : BigEtaleSite.{0}) (X : B.Scheme) [ConnectedSpace X.obj] (x : GeometricPoint X.obj)
    {Y : Scheme.{0}} [IsNoetherian Y] (f : X.obj ⟶ Y) (q : ℕ) :
    (∀ L : EtaleModules.{0,0} Λ X.obj, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ X.obj.smallEtaleTopology L →
      IsConstructibleEtaleModule Λ (((etaleModuleDirectImage.{0,0} Λ f).rightDerived q).obj L)) ↔
    (∀ N : FiniteTypeContinuousModule.{0,1,1} Λ (EtaleFundamentalGroup X.obj x), Simple N →
      IsConstructibleEtaleModule Λ (((etaleModuleDirectImage.{0,0} Λ f).rightDerived q).obj
        ((representationSheaf B X x Λ).obj N))) := by
  constructor
  · intro h N _
    apply h
    let A := (finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite B X x Λ).inverse.obj N
    exact isLocallyConstantWith_of_iso.{0} Λ _ ((representationSheafIsoFiniteTypeLocallyConstant B X x Λ).app N).symm A.property
  · exact directImage_lisse_of_simpleMonodromy Λ B X x f q

variable (k : Type) [Field k] [IsAlgClosed k] (ℓ a : ℕ) [Fact ℓ.Prime]
local notation "R" => ZMod (ℓ^(a+1))
local notation "V" => Spec (.of (MvPolynomial (Fin 3) k))
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (R) (V)) i
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (R) f
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (R) f
local notation "Wg" g:arg => (PrimeSpectrum.basicOpen g : (V).Opens)
local notation "site" W:arg => BigEtaleSite.containing (Scheme.Opens.toScheme (X := V) W)
local notation "item" W:arg => (site W).obj (Scheme.Opens.toScheme (X := V) W) (BigEtaleSite.contains_containing _)

/-- For all complexes on affine three-space at the given precision, it
suffices to test simple continuous representations on principal opens,
among them only those whose sheaf lacks the curve-parameter filtration. -/
theorem hasThreeSpacePerverseTruncations_of_remainingSimpleMonodromy (hi : IsUnit (ℓ : k))
    (test : ∀ (g : MvPolynomial (Fin 3) k), g ≠ 0 → ∀ [ConnectedSpace (Scheme.Opens.toScheme (X := V) (Wg g))]
      (x : GeometricPoint (Scheme.Opens.toScheme (X := V) (Wg g)))
      (N : FiniteTypeContinuousModule.{0,1,1} (R) (EtaleFundamentalGroup (Scheme.Opens.toScheme (X := V) (Wg g)) x)),
      Simple N →
      let F := (representationSheaf (site (Wg g)) (item (Wg g)) x (R)).obj N
      ¬IsCurveParameterFiltered k (R) 3 (Wg g) F →
        IsConstructibleEtaleModule (R) (((D (Scheme.Opens.ι (X := V) (Wg g))).rightDerived 1).obj F)) :
    HasVectorPerverseTruncations k 3 (R) := by
  apply hasVectorPerverseTruncations_of_window
  intro K ge le
  obtain ⟨A,na,la,lb⟩ := exists_opens_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule (R)
    (K.property.2 (-2)) (K.property.2 (-1))
  obtain ⟨B,nb,lc,_⟩ := exists_opens_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule (R)
    (K.property.2 0) (K.property.2 0)
  obtain ⟨x,hx⟩ := nonempty_preirreducible_inter A.isOpen B.isOpen na nb
  obtain ⟨_,⟨g,rfl⟩,hxg,sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    hx (A.isOpen.inter B.isOpen)
  let W : (V).Opens := Wg g
  have hg : g ≠ 0 := by rintro rfl; simp at hxg
  have ne : (W : Set (V)).Nonempty := ⟨x,hxg⟩
  have ra : Set.range W.ι.base ⊆ Set.range A.ι.base := by rw [W.range_ι,A.range_ι]; exact fun _ h ↦ (sub h).1
  have rb : Set.range W.ι.base ⊆ Set.range B.ι.base := by rw [W.range_ι,B.range_ι]; exact fun _ h ↦ (sub h).2
  have ls : ∀ i : ℤ, -2 ≤ i → i ≤ 0 → Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (R)
      W.toScheme.smallEtaleTopology ((I W.ι).obj ((H i).obj K.obj)) := by
    intro i lo high
    rcases (show i=(-2) ∨ i=(-1) ∨ i=0 by omega) with rfl|rfl|rfl
    · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset (R) _ la _ ra
    · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset (R) _ lb _ ra
    · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset (R) _ lc _ rb
  apply threeSpacePerverseTruncation_of_denseFirstDirectImage k _ (by simpa using hi.pow (a+1)) K ge le W ne ls
  have : Nonempty W.toScheme := ne.to_subtype
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  let x₀ := GeometricPoint.ofPoint W.toScheme (genericPoint W.toScheme)
  apply directImage_lisse_of_simpleMonodromy (R) (site W) (item W) x₀ W.ι 1 _ _ (ls _ (by decide) (by decide))
  intro N hs
  let F := (representationSheaf (site W) (item W) x₀ (R)).obj N
  by_cases h : IsCurveParameterFiltered k (R) 3 W F
  · obtain ⟨_,hc⟩ := curveParameterFiltered_firstDirectImage k ℓ a hi 3 W W ne le_rfl F h
    have ee : (V).homOfLE (le_refl W) = 𝟙 W.toScheme := by
      rw [←cancel_mono W.ι,Scheme.homOfLE_ι,Category.id_comp]
    rw [ee] at hc
    exact (IsConstructibleEtaleModule (X := V) (R)).prop_of_iso
      (((D W.ι).rightDerived 1).mapIso ((etaleModuleInverseImageIdIso.{0,0} (R) W.toScheme).app F)) hc
  · exact test g hg x₀ N hs h

end DimensionGrowth.Fourier
