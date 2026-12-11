/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityIncidenceCutBoundary
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityCanonicalSelectorStability

/-! On an open deciding every test, coincident scheme-point supports give
a natural comparison of the two independently constructed cut functors. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open Deligne EtaleCompactSections EtaleLinearHom
open scoped Classical ZeroObject
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} (R : Type) [CommRing R]
local notation "Sh" => ModSheaf X R
local notation "part" O:arg => etaleModuleOpenRestriction (Scheme.Opens.ι O) R ⋙ extensionByZero (Scheme.Opens.ι O) R
local notation "edge" O:arg => constructibleBoundaryFunctor (R := R) O

private def fullBranch (O : X.Opens) (full : O = ⊤) (A B : (Sh) ⥤ (Sh)) :
    constructibleOpenFunctor O A B ≅ A := by
  let adj := extensionByZeroAdjunction (R := R) O.ι
  have all (x : X) : x ∈ Set.range O.ι := by rw [Scheme.Opens.range_ι,full]; trivial
  have iso (F : Sh) : IsIso (adj.counit.app F) :=
    extensionByZeroCounit_isIso_of_boundary O.ι F (fun x out ↦ (out (all x)).elim)
  have : IsIso adj.counit := NatIso.isIso_of_isIso_app _
  have zero : IsZero (B ⋙ (edge O)) := Functor.isZero _ (fun F ↦ isZero_cokernel_of_epi (adj.counit.app (B.obj F)))
  let L := A ⋙ (part O)
  let Q := B ⋙ (edge O)
  have : IsIso (biprod.inl : L ⟶ L ⊞ Q) := (ShortComplex.Splitting.ofHasBinaryBiproduct L Q).shortExact.isIso_f_iff.mpr zero
  exact biprod.uniqueUpToIso L Q (pointwiseBinaryBicone.isBilimit L Q) ≪≫
    (asIso (biprod.inl : L ⟶ L ⊞ Q)).symm ≪≫ Functor.isoWhiskerLeft A (asIso adj.counit) ≪≫ A.rightUnitor

private def emptyBranch (O : X.Opens) (empty : O = ⊥) (A B : (Sh) ⥤ (Sh)) :
    constructibleOpenFunctor O A B ≅ B := by
  let adj := extensionByZeroAdjunction (R := R) O.ι
  have z (F : Sh) : IsZero ((part O).obj F) := by
    apply geometricStalks_conservative.isZero_iff.mpr
    intro x
    apply extensionByZero_boundary
    rw [Scheme.Opens.range_ι,empty]
    exact id
  let L := A ⋙ (part O)
  let Q := B ⋙ (edge O)
  have zero : IsZero L := Functor.isZero _ (fun F ↦ z (A.obj F))
  have : IsIso (biprod.snd : L ⊞ Q ⟶ Q) := (ShortComplex.Splitting.ofHasBinaryBiproduct L Q).shortExact.isIso_g_iff.mpr zero
  let proj : 𝟭 (Sh) ⟶ (edge O) :=
    { app := fun F ↦ cokernel.π (adj.counit.app F)
      naturality := fun F G h ↦ by simp [constructibleBoundaryFunctor,adj,cokernel.map] }
  have iso (F : Sh) : IsIso (proj.app F) := by
    change IsIso (cokernel.π (adj.counit.app F))
    rw [(z F).eq_of_src (adj.counit.app F) 0]
    infer_instance
  have : IsIso proj := NatIso.isIso_of_isIso_app _
  exact biprod.uniqueUpToIso L Q (pointwiseBinaryBicone.isBilimit L Q) ≪≫
    asIso (biprod.snd : L ⊞ Q ⟶ Q) ≪≫ Functor.isoWhiskerLeft B (asIso proj).symm ≪≫ B.rightUnitor

private theorem decidedSelector [Nonempty X] (T : OpenClosedCut X)
    (tests : ∀ O ∈ T.opens, O = ⊤ ∨ O = ⊥) :
    (T.support = Set.univ ∧ Nonempty (T.selector R ≅ 𝟭 _)) ∨ (T.support = ∅ ∧ Nonempty (T.selector R ≅ 0)) := by
  classical
  induction T with
  | retain => exact .inl ⟨rfl,⟨Iso.refl _⟩⟩
  | discard => exact .inr ⟨rfl,⟨Iso.refl _⟩⟩
  | branch O l r hl hr =>
    have left := hl (fun V hv ↦ tests V (Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)))
    have right := hr (fun V hv ↦ tests V (Finset.mem_insert_of_mem (Finset.mem_union_right _ hv)))
    rcases tests O (Finset.mem_insert_self ..) with full | empty
    · let iso := fullBranch R O full (l.selector R) (r.selector R)
      have eq : (OpenClosedCut.branch O l r).support = l.support := by simp [OpenClosedCut.support,full]
      exact left.imp (fun ⟨s,e⟩ ↦ ⟨eq.trans s,⟨iso ≪≫ e.some⟩⟩) (fun ⟨s,e⟩ ↦ ⟨eq.trans s,⟨iso ≪≫ e.some⟩⟩)
    · let iso := emptyBranch R O empty (l.selector R) (r.selector R)
      have eq : (OpenClosedCut.branch O l r).support = r.support := by simp [OpenClosedCut.support,empty]
      exact right.imp (fun ⟨s,e⟩ ↦ ⟨eq.trans s,⟨iso ≪≫ e.some⟩⟩) (fun ⟨s,e⟩ ↦ ⟨eq.trans s,⟨iso ≪≫ e.some⟩⟩)

/-- On a nonempty scheme deciding every test in both trees, equality of
their supports yields one natural isomorphism on all coefficients. -/
theorem selectorIso_of_decidedCuts [Nonempty X] (A B : OpenClosedCut X)
    (same : A.support = B.support) (tests : ∀ O ∈ A.opens ∪ B.opens, O = ⊤ ∨ O = ⊥) :
    Nonempty (A.selector R ≅ B.selector R) := by
  classical
  have l := decidedSelector R A (fun O h ↦ tests O (Finset.mem_union_left _ h))
  have r := decidedSelector R B (fun O h ↦ tests O (Finset.mem_union_right _ h))
  rcases l with ⟨a,e⟩ | ⟨a,e⟩ <;> rcases r with ⟨b,f⟩ | ⟨b,f⟩
  · exact ⟨e.some ≪≫ f.some.symm⟩
  · exact (Set.univ_nonempty.ne_empty (a.symm.trans (same.trans b))).elim
  · exact (Set.univ_nonempty.ne_empty (b.symm.trans (same.symm.trans a))).elim
  · exact ⟨e.some ≪≫ f.some.symm⟩

end DimensionGrowth.EndpointOrthogonality
