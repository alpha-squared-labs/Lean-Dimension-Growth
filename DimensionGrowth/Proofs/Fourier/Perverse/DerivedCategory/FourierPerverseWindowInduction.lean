/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseWindowSupport
public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseThreeSpaceWindow
import StacksFrontier.Topology.Sober.Generization
import StacksFrontier.Topology.Spectral.BijectionHomeomorph
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.SpecializationTrdeg
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowTruncation
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! Noetherian induction at each ordinary cohomological degree of a bounded window. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "A₀" => EtaleModules.{0,0} Λ (V)
local notation "P" => vectorBoundedConstructible k m Λ
local notation "U" => vectorUpperCondition k m Λ 0
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i
local notation "G" s:arg => etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb (GeometricPoint.hom s)


local notation "bottomSupport" l:arg K:arg => smallEtaleSupport ((etaleModuleForgetAb.{0,0} Λ (V)).obj ((H l).obj (ObjectProperty.FullSubcategory.obj K)))


/-- Pointwise comparisons needed to remove the bottom degree −d.
Only negative cohomology of the comparison must be constructible. -/
@[expose] def HasVectorWindowPointComparisons (d : ℕ) : Prop :=
  ∀ (K : (P).FullSubcategory), K.obj.IsGE (-(d:ℤ)) → K.obj.IsLE 0 →
    ∀ x : (V), (d+1 : ℕ) ≤ residueTrdeg k (fourierVectorBase k m) x →
    ∃ (Y : DerivedCategory.Plus (A₀)) (u : K.obj ⟶ Y),
      Y.IsGE (-(d:ℤ)) ∧
      (∀ i : ℤ, -(d:ℤ) ≤ i → i < 0 → IsConstructibleEtaleModule Λ ((H i).obj Y)) ∧
      (∀ X : (P).FullSubcategory, (U) X → ∀ h : X.obj ⟶ Y, h = 0) ∧
      ∀ s : GeometricPoint (V), s.hom default = x → Mono ((G s).map ((H (-(d:ℤ))).map u))

/-- Once degree −d satisfies its support inequality, split it off by the
ordinary truncation triangle. Its quotient has a shorter window. -/
private theorem truncateSupportedBottom (d : ℕ) (K : (P).FullSubcategory)
    (le : K.obj.IsLE 0)
    (support : ∀ x ∈ (bottomSupport (-(d:ℤ)) K),
      ¬ (d+1 : ℕ) ≤ residueTrdeg k (fourierVectorBase k m) x)
    (ge : K.obj.IsGE (-(d:ℤ)))
    (shorter : ∀ D : (P).FullSubcategory, D.obj.IsGE (-(d:ℤ)+1) → D.obj.IsLE 0 →
      (U).extensionProduct (U).rightOrthogonal D) :
    (U).extensionProduct (U).rightOrthogonal K := by
  let t := (P).tStructure (DerivedCategory.Plus.TStructure.t (C := (A₀)))
  let a : ℤ := -(d:ℤ)
  let L := (t.truncLT (a+1)).obj K
  let R := (t.truncGE (a+1)).obj K
  have : t.IsGE K a := ((P).tStructure_isGE_iff _ _ _).mpr ge
  have : t.IsLE K 0 := ((P).tStructure_isLE_iff _ _ _).mpr le
  have geR : t.IsGE R (a+1) := inferInstanceAs (t.IsGE ((t.truncGE (a+1)).obj K) (a+1))
  have leR : t.IsLE R 0 := inferInstanceAs (t.IsLE ((t.truncGE (a+1)).obj K) 0)
  have leL : t.IsLE L a := t.isLE_truncLT_obj K (a+1) a (by omega)
  have geL : t.IsGE L a := inferInstanceAs (t.IsGE ((t.truncLT (a+1)).obj K) a)
  have upper : (U) L := by
    intro i s n hn high
    rcases lt_trichotomy i a with lt | eq | gt
    · have : L.obj.IsGE a := ((P).tStructure_isGE_iff _ _ _).mp geL
      exact (G s).map_isZero (DerivedCategory.Plus.isZero_homology_of_isGE L.obj a i lt)
    · subst i
      let T := (P).ι.mapTriangle.obj ((t.triangleLTGE (a+1)).obj K)
      have dist := (P).ι.map_distinguished _ (t.triangleLTGE_distinguished (a+1) K)
      have iso := DerivedCategory.Plus.isIso_homologyMap_mor₁_of_isGE₃ T dist a (a+1)
        (((P).tStructure_isGE_iff _ _ _).mp geR) (by omega)
      apply IsZero.of_iso _ ((G s).mapIso (asIso ((H a).map T.mor₁)))
      by_contra live
      have large : d+1 ≤ n := by dsimp [a] at high; omega
      exact support _ ⟨s,rfl,live⟩ ((show ((d+1 : ℕ) : Cardinal) ≤ n by exact_mod_cast large).trans hn)
    · have : L.obj.IsLE a := ((P).tStructure_isLE_iff _ _ _).mp leL
      exact (G s).map_isZero (DerivedCategory.Plus.isZero_homology_of_isLE L.obj a i gt)
  have glue : (U).extensionProduct ((U).extensionProduct (U).rightOrthogonal) K :=
    ⟨L,R,_,_,_,t.triangleLTGE_distinguished (a+1) K,upper,
      shorter R (((P).tStructure_isGE_iff _ _ _).mp geR) (((P).tStructure_isLE_iff _ _ _).mp leR)⟩
  rw [←ObjectProperty.extensionProduct_assoc] at glue
  exact ObjectProperty.monotone_extensionProduct_left _
    (ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl) K glue

/-- Removing a generic point of the bottom support decreases its closed
envelope. This reduces an arbitrary ordinary window by one degree. -/
theorem vectorPerverseTruncation_windowStep (d : ℕ)
    (compare : HasVectorWindowPointComparisons k m Λ d)
    (shorter : ∀ D : (P).FullSubcategory, D.obj.IsGE (-(d:ℤ)+1) → D.obj.IsLE 0 →
      (U).extensionProduct (U).rightOrthogonal D)
    (K : (P).FullSubcategory) (ge : K.obj.IsGE (-(d:ℤ))) (le : K.obj.IsLE 0) :
    (U).extensionProduct (U).rightOrthogonal K := by
  classical
  let π := fourierVectorBase k m
  have : LocallyOfFiniteType π := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : SpectralSpace (V) := Scheme.spectralSpace_of_compactSpace_quasiSeparatedSpace _
  have aux (Z : TopologicalSpace.Closeds (V)) : ∀ D : (P).FullSubcategory, D.obj.IsGE (-(d:ℤ)) → D.obj.IsLE 0 →
      (bottomSupport (-(d:ℤ)) D) ⊆ (Z : Set (V)) → (U).extensionProduct (U).rightOrthogonal D := by
    apply (wellFounded_lt (α := TopologicalSpace.Closeds (V))).induction Z
    clear Z
    intro Z ih D geD leD incl
    by_cases high : ∃ q ∈ (bottomSupport (-(d:ℤ)) D), (d+1 : ℕ) ≤ residueTrdeg k π q
    · obtain ⟨q,hq,qd⟩ := high
      have : QuasiSober (Z : Set (V)) := Z.isClosed.isClosedEmbedding_subtypeVal.quasiSober
      let q' : (Z : Set (V)) := ⟨q,incl hq⟩
      let comp : irreducibleComponents (Z : Set (V)) :=
        ⟨irreducibleComponent q',irreducibleComponent_mem_irreducibleComponents q'⟩
      let eta := genericPoints.ofComponent comp
      let x : (V) := eta.val.val
      have xq : x ⤳ q := (subtype_specializes_iff _ _).mp
        ((genericPoints.isGenericPoint_ofComponent comp).specializes (show q' ∈ comp.val from mem_irreducibleComponent))
      have dim : (d+1 : ℕ) ≤ residueTrdeg k π x := by
        by_cases eq : x=q
        · rwa [eq]
        · exact qd.trans (trdeg_residueField_lt_of_specialization k (V) π xq eq).le
      obtain ⟨Y,f,geY,hc,ro,hm⟩ := compare D geD leD x dim
      obtain ⟨L,R,i,p,b,hd,geL,leL,hr,sub,hx⟩ := vectorWindow_removePointInDegree k m Λ (-(d:ℤ)) (by omega) D geD x Y f geY hc ro hm
      let Z' := TopologicalSpace.Closeds.closure (bottomSupport (-(d:ℤ)) L)
      have sub' : (bottomSupport (-(d:ℤ)) L) ⊆ (Z : Set (V)) := sub.trans incl
      have lt : Z' < Z := lt_of_le_not_ge (TopologicalSpace.Closeds.closure_le.mpr sub') (by
        intro h
        have mem : x ∈ closure (bottomSupport (-(d:ℤ)) L) := h eta.val.property
        obtain ⟨y,hy,sp⟩ := (constructibleModule_smallSupport Λ _ (L.property.2 (-(d:ℤ)))).exists_mem_specializes_of_mem_closure mem
        have eq : (⟨y,sub' hy⟩ : (Z : Set (V))) = eta.val :=
          TopologicalSpace.forall_specializes_eq_of_mem_genericPoints eta.property _
            ((subtype_specializes_iff _ _).mpr sp)
        have eqx : y = x := congrArg Subtype.val eq
        exact hx (eqx ▸ hy))
      have good := ih Z' lt L geL leL subset_closure
      have glue : ((U).extensionProduct (U).rightOrthogonal).extensionProduct (U).rightOrthogonal D :=
        ⟨L,R,i,p,b,hd,good,hr⟩
      rw [ObjectProperty.extensionProduct_assoc] at glue
      exact ObjectProperty.monotone_extensionProduct_right (U)
        (ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl) D glue
    · exact truncateSupportedBottom k m Λ d D leD (fun x hx large ↦ high ⟨x,hx,large⟩) geD shorter
  exact aux (TopologicalSpace.Closeds.closure (bottomSupport (-(d:ℤ)) K)) K ge le subset_closure

/-- In dimension m the only point comparisons still needed have
2 ≤ d < m and concern points of residue dimension at least d+1. -/
theorem hasVectorPerverseTruncations_of_pointComparisons
    (compare : ∀ d : ℕ, 2 ≤ d → d < m → HasVectorWindowPointComparisons k m Λ d) :
    HasVectorPerverseTruncations k m Λ := by
  have windows (d : ℕ) : d < m → ∀ K : (P).FullSubcategory, K.obj.IsGE (-(d:ℤ)) →
      K.obj.IsLE 0 → (U).extensionProduct (U).rightOrthogonal K := by
    induction d with
    | zero =>
      intro _ K ge le
      exact vectorPerverseTruncation_twoDegrees k m Λ K
        ((DerivedCategory.Plus.TStructure.t (C := (A₀))).isGE_of_ge K.obj (-1) (-(0:ℤ)) (by decide)) le
    | succ d ih =>
      intro lt K ge le
      by_cases zero : d = 0
      · subst d
        exact vectorPerverseTruncation_twoDegrees k m Λ K ge le
      · apply vectorPerverseTruncation_windowStep k m Λ (d+1) (compare _ (by omega) lt) _ K ge le
        intro D hD lD
        apply ih (by omega) D _ lD
        convert hD using 1
        push_cast
        ring
  apply hasVectorPerverseTruncations_of_window
  intro K ge le
  by_cases pos : 0 < m
  · apply windows (m-1) (by omega) K _ le
    convert ge using 1
    omega
  · apply vectorPerverseTruncation_twoDegrees k m Λ K _ le
    exact (DerivedCategory.Plus.TStructure.t (C := (A₀))).isGE_of_ge K.obj (-1) (1-(m:ℤ)) (by omega)

end DimensionGrowth.Fourier
