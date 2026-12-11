/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierFiniteSupport
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverSchemeDeck
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Detection

/-! Finite affine covers in every étale slice, and quasi-compactness
of all their Čech intersections over a quasi-compact quasi-separated base. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}}

/-- Every covering sieve of an arbitrary quasi-compact test object contains
a finite family of affine étale objects jointly covering it. -/
theorem etaleObject_finiteAffineRefinement (T : X.Etale) [CompactSpace T.left]
    (D : Sieve T) (cover : D ∈ X.smallEtaleTopology T) :
    ∃ (s : Finset T.left) (V : s → Over T),
      (∀ i, IsAffine (V i).left.left) ∧ (∀ i, D (V i).hom) ∧
      Sieve.ofArrows (fun i ↦ (V i).left) (fun i ↦ (V i).hom) ∈ X.smallEtaleTopology T := by
  classical
  have affineAt (x : T.left) : ∃ V : Over T,
      IsAffine V.left.left ∧ D V.hom ∧ x ∈ Set.range V.hom.left := by
    obtain ⟨W,g,w,hg,hx⟩ := (covering_iff _).mp cover x
    let a := W.left.affineCover.f (W.left.affineCover.idx w)
    let V := Scheme.Etale.mk (a ≫ W.hom)
    let j : V ⟶ W := MorphismProperty.Over.homMk a
    obtain ⟨v,hv⟩ := W.left.affineCover.covers w
    exact ⟨Over.mk (j ≫ g),inferInstanceAs (IsAffine (W.left.affineCover.X _)),
      D.downward_closed hg j,v,(Scheme.Hom.comp_apply a g.left v).trans ((congrArg g.left hv).trans hx)⟩
  choose V aff mem covered using affineAt
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ Set.range (V x).hom.left)
    (fun x ↦ (V x).hom.left.isOpenMap.isOpen_range) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x,covered x⟩)
  refine ⟨s,fun i ↦ V i.val,fun i ↦ aff _,fun i ↦ mem _,(covering_iff _).mpr ?_⟩
  intro x
  obtain ⟨i,hi,v,hv⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨_,_,v,Sieve.ofArrows_mk _ _ (⟨i,hi⟩ : s),hv⟩

private theorem compact_etale_iso {U V : X.Etale} (e : U ≅ V) [CompactSpace V.left] :
    CompactSpace U.left :=
  let i := (Scheme.Etale.forget X ⋙ Over.forget X).mapIso e
  @QuasiCompact.compactSpace_of_compactSpace U.left V.left i.hom (quasiCompact_of_isIso i.hom) inferInstance

/-- All finite products of compact étale test schemes remain compact. -/
theorem compact_etale_finProduct [CompactSpace X] [QuasiSeparatedSpace X]
    (n : ℕ) (V : Fin n → X.Etale) (qc : ∀ i, CompactSpace (V i).left) :
    CompactSpace (∏ᶜ V).left := by
  induction n with
  | zero =>
    let h := isLimitEquivIsTerminalOfIsEmpty _ _ (limit.isLimit (Discrete.functor V))
    let b : IsTerminal (baseObject X) := IsTerminal.ofUniqueHom (fun U ↦ toBase U) (fun _ f ↦ eq_toBase f)
    exact @compact_etale_iso _ _ _ (h.uniqueUpToIso b) (inferInstanceAs (CompactSpace X))
  | succ n ih =>
    let W := ∏ᶜ fun j : Fin n ↦ V j.succ
    have : CompactSpace W.left := ih _ (fun j ↦ qc j.succ)
    have : CompactSpace (V 0).left := qc 0
    have : QuasiCompact (V 0).hom := @quasiCompact_of_compactSpace (V 0).left X (V 0).hom (qc 0) inferInstance
    let P := coverProduct_isPullback (V 0) W
    have : CompactSpace ((V 0) ⨯ W).left :=
      QuasiCompact.compactSpace_of_compactSpace P.isoPullback.hom
    let l := extendFanIsLimit V (limit.isLimit _) (prodIsProd (V 0) W)
    exact @compact_etale_iso _ _ _ ((limit.isLimit (Discrete.functor V)).conePointUniqueUpToIso l) (inferInstanceAs (CompactSpace ((V 0) ⨯ W).left))

/-- Under the étale slice equivalence, compactness of each finite
intersection is exactly compactness of its underlying test scheme. -/
theorem compact_etale_slice_finProduct (T : X.Etale) [CompactSpace T.left] [QuasiSeparatedSpace T.left]
    (n : ℕ) (V : Fin n → Over T) (qc : ∀ i, CompactSpace (V i).left.left) :
    CompactSpace (∏ᶜ V).left.left := by
  let E := (DimensionGrowth.ArtinSchreierTwist.sliceEquiv T).functor
  have : CompactSpace (∏ᶜ fun i ↦ E.obj (V i)).left :=
    compact_etale_finProduct n _ qc
  exact compact_etale_iso (X := T.left) (U := E.obj (∏ᶜ V)) (PreservesProduct.iso E V)

end DimensionGrowth.EtaleCompactSections
