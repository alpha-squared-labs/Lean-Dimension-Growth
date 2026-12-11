/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityIntrinsicClosureSelector

/-! Once the successive relative interiors exhaust the scheme locus,
adding more layers leaves the selector naturally isomorphic on all
coefficient sheaves. Consequently the chart comparison permits different
ambient dimensions on the two sides. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open scoped ZeroObject
namespace DimensionGrowth.EndpointOrthogonality
open Deligne EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} (R : Type) [CommRing R]
local notation "Sh" => Sheaf X.smallEtaleTopology (ModuleCat.{0} R)

private def pairCongr {A B C D : (Sh) ⥤ (Sh)} (a : A ≅ C) (b : B ≅ D) :
    constructiblePairFunctor A B ≅ constructiblePairFunctor C D := by
  refine NatIso.ofComponents (fun F ↦ biprod.mapIso (a.app F) (b.app F)) ?_
  intro F G h
  apply biprod.hom_ext
  · simp [constructiblePairFunctor,Category.assoc,a.hom.naturality]
  · simp [constructiblePairFunctor,Category.assoc,b.hom.naturality]

private def branchCongr {A B C D : (Sh) ⥤ (Sh)} (O : X.Opens) (a : A ≅ C) (b : B ≅ D) :
    constructibleOpenFunctor O A B ≅ constructibleOpenFunctor O C D :=
  pairCongr R (Functor.isoWhiskerRight a _) (Functor.isoWhiskerRight b _)

private def layers (W : Set X) : ℕ → Set X
  | 0 => W
  | d+1 => layers (W ∩ closure (closure W \ W)) d

private theorem layers_subset (W : Set X) (d : ℕ) : layers W d ⊆ W := by
  induction d generalizing W with
  | zero => exact Set.Subset.rfl
  | succ d ih => exact (ih _).trans Set.inter_subset_left

private theorem support_eq (W : Set X) (d : ℕ) : (schemeSupportCut W d).support=W \ layers W d := by
  induction d generalizing W with
  | zero => simp [schemeSupportCut,OpenClosedCut.support,layers]
  | succ d ih =>
    ext x
    let B := closure W \ W
    have a : x ∈ W → x ∈ closure W := fun h ↦ subset_closure h
    have b : x ∈ closure W → x ∉ W → x ∈ closure B := fun h n ↦ subset_closure ⟨h,n⟩
    have c : x ∈ layers (W ∩ closure B) d → x ∈ W ∧ x ∈ closure B := fun h ↦ layers_subset _ _ h
    simp only [schemeSupportCut,OpenClosedCut.support,ih,layers,Set.mem_union,Set.mem_inter_iff,
      Set.mem_sdiff,Set.mem_compl_iff,Set.mem_empty_iff_false,Set.mem_univ,schemeSupportExterior]
    change ((_ ∧ False) ∨ (¬ (x ∉ closure W) ∧ ((x ∉ closure B ∧ True) ∨
      (¬ (x ∉ closure B) ∧ ((x ∈ W ∧ x ∈ closure B) ∧ x ∉ layers (W ∩ closure B) d))))) ↔ _
    tauto

private def zeroSelector (T : OpenClosedCut X) (h : T.support=∅) : T.selector R ≅ 0 := by
  apply (Functor.isZero_iff _ |>.mpr ?_).iso (isZero_zero _)
  intro F
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms (ModuleCat.{0} R)).isZero_iff).mpr
  rintro ⟨_,⟨x⟩⟩
  apply ((T.selector_stalks R F) _ (geometricPoint x)).2
  simp [h]

private def stableLayers (W : Set X) (d e : ℕ) (empty : layers W d=∅) :
    (schemeSupportCut W (d+e)).selector R ≅ (schemeSupportCut W d).selector R := by
  induction d generalizing W with
  | zero =>
    change W=∅ at empty
    subst W
    apply zeroSelector
    simp [support_eq]
  | succ d ih =>
    rw [Nat.succ_add]
    exact branchCongr R _ (Iso.refl _) (branchCongr R _ (Iso.refl _) (ih _ empty))

/-- Any two depths exhausting the same scheme locus give naturally isomorphic
selectors. This compares all transition maps of arbitrary signed diagrams. -/
@[no_expose] def schemeSupportSelector_depthIso (W : Set X) (d e : ℕ)
    (hd : (schemeSupportCut W d).support=W) (he : (schemeSupportCut W e).support=W) :
    (schemeSupportCut W d).selector R ≅ (schemeSupportCut W e).selector R := by
  have done_ (a : ℕ) (h : (schemeSupportCut W a).support=W) : layers W a=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have yes : x ∈ W := layers_subset _ _ hx
    have mem : x ∈ W \ layers W a := (support_eq W a) ▸ h.symm ▸ yes
    exact mem.2 hx
  exact (stableLayers R W d e (done_ d hd)).symm ≪≫
    eqToIso (congrArg (fun a ↦ (schemeSupportCut W a).selector R) (Nat.add_comm d e)) ≪≫
    stableLayers R W e d (done_ e he)

variable {K : Type} [Field K] [IsAlgClosed K] {n m b c : ℕ}
    (S : Set (Vec K n)) (T : Set (Vec K m)) (cx : complexity S b) (cy : complexity T c)
    {Z Y : Scheme.{0}} (π : Z ⟶ Spec (.of (fourierComponentRing S)))
    (τ : Y ⟶ Spec (.of (fourierComponentRing T))) [IsOpenImmersion π] [IsOpenImmersion τ]

/-- Along an open map, including a finite étale cover between unit charts, the
two independently chosen *actual* selectors are naturally isomorphic if
their scheme loci agree under inverse image. Ambient dimensions may differ. -/
@[no_expose] def chartSelector_openMapIso (g : Y ⟶ Z) (opn : IsOpenMap g)
    (same : g ⁻¹' π ⁻¹' fourierSchemeDomain S cx=τ ⁻¹' fourierSchemeDomain T cy) :
    chartSelector S π R ⋙ arithmeticPullback g (ModuleCat.{0} R) ≅
      arithmeticPullback g (ModuleCat.{0} R) ⋙ chartSelector T τ R := by
  let W := τ ⁻¹' fourierSchemeDomain T cy
  have hs : (schemeSupportCut W (n+1)).support=W := by
    change (schemeSupportCut (τ ⁻¹' fourierSchemeDomain T cy) (n+1)).support=_
    rw [←same,←schemeSupportCut_pull g opn,←chartSupportCut_eq_scheme S cx π,
      OpenClosedCut.support_pull,chartSupportCut_support S π cx]
    exact same
  have ht : (schemeSupportCut W (m+1)).support=W := by
    change (schemeSupportCut (τ ⁻¹' fourierSchemeDomain T cy) (m+1)).support=_
    rw [←chartSupportCut_eq_scheme T cy τ,chartSupportCut_support T τ cy]
  refine chartSelector_openMap S cx π g opn R ≪≫ Functor.isoWhiskerLeft _ ?_
  rw [same]
  change (schemeSupportCut W (n+1)).selector R ≅ (chartSupportCut T τ).selector R
  rw [chartSupportCut_eq_scheme T cy τ]
  exact schemeSupportSelector_depthIso R W (n+1) (m+1) hs ht

end DimensionGrowth.EndpointOrthogonality
