/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightFiniteParameterStrata
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightParameterRankBound
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalComponent
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightFiniteParameterSupport
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierLisseStratification

/-! Dimension descent for the highest weight on the original parameter
locus. The remaining local construction takes place on a positive-dimensional
principal open of a closed irreducible parameter variety. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth
open Deligne EllipticArtinSchreier DimensionGrowth.Fourier DimensionGrowth.Fourier.FiniteParameterChart
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical

@[expose] def TopWeightPiece {k : Type} [Field k] [Fintype k] {p n : ℕ}
    (H : EtaleData) (A : Phase k p n) (ψ : AddChar k ℂ) (i a : ℕ) (U : Set (Vec (Alg k) p)) : Prop :=
  (∀ z ∈ U, H.weightRank A ψ z i i = 0) ∨
    (∀ z ∈ U, H.weightRank A ψ z i i ≠ 0) ∧ Nonempty (TopWeightEndomorphismData H A ψ i a U)

/-- On a specified positive-dimensional principal open a single
bounded-degree dense refinement suffices. The rank cutoff and the
nonempty weight support are tested on the original open. -/
@[expose] def TopWeightPrincipalRefinements (H : EtaleData) : Prop :=
  ∀ b c : ℕ, ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ)
    (A : Phase k p n) (ψ : AddChar k ℂ) (i : ℕ), ringChar k ≠ 2 → ψ ≠ 1 → A.bounded b → A.definedOver →
    i ≤ 2*n → ∀ (C : Set (Vec (Alg k) p)) (a : ℕ), complexity C c → algebraicSet C →
    (vanishingIdeal (Alg k) C).IsPrime → affineDim C = a → 0 < a →
    ∀ h : Poly (Alg k) p, h ∉ vanishingIdeal (Alg k) C → h.totalDegree ≤ c →
      let I := vanishingIdeal (Alg k) C
      (∀ z ∈ points I h, ∀ j > i, H.rank A ψ z j = 0) →
      (∃ z ∈ points I h, H.weightRank A ψ z i i ≠ 0) →
      ∃ g : Poly (Alg k) p, g ∉ I ∧ g.totalDegree ≤ N ∧ points I g ⊆ points I h ∧
        TopWeightPiece H A ψ i a (points I g)

variable (raw : EtaleData) (ι : Coeff →+* ℂ)
local notation "σ" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
local notation "H" => ((σ).withBettiGraphRanks ι).withGeometricRanks ι

private theorem arithmeticSeed_componentPiece (localInput : TopWeightPrincipalRefinements (H)) (b p c : ℕ) :
    ∃ B : ℕ, ∀ (k : Type) [Field k] [Fintype k] (n : ℕ) (A : Phase k p n) (ψ : AddChar k ℂ) (i : ℕ),
      ringChar k ≠ 2 → ψ ≠ 1 → A.bounded b → A.definedOver → i ≤ 2*n →
      ∀ (S C : Set (Vec (Alg k) p)) (a : ℕ), complexity S c → affineDim S = a → topComponent S C a →
      (∀ z ∈ S, ∀ j > i, (H).rank A ψ z j = 0) →
      ∃ U, complexity U B ∧ U ⊆ S ∧ affineDim U = a ∧ TopWeightPiece (H) A ψ i a U ∧
        dimAtMost (C \ U) ((a : ℤ)-1) := by
  classical
  obtain ⟨F,finite⟩ := finiteParameterSubset_bounds c
  obtain ⟨M,component⟩ := uniformParameterComponentComplexity c p
  let d := max M (c*c)
  obtain ⟨N,refineOpen⟩ := localInput b d
  let t := p+(max d N+1)+1
  refine ⟨max F (M+t+M*t),?_⟩
  intro k _ _ n A ψ i odd nt size desc degree S C a cs dim top cut
  cases a with
  | zero =>
    obtain ⟨x,on,rfl⟩ := finiteParameterComponent_eq_singleton dim top
    have sub := Set.singleton_subset_iff.mpr on
    refine ⟨{x},((finite _ _ S {x} cs (Or.inr ⟨0,dim,by simp⟩) sub).2).enlarge (le_max_left ..),
      sub,top.2.2.1,?_,Or.inl (Set.sdiff_self)⟩
    by_cases zero : (H).weightRank A ψ x i i = 0
    · exact Or.inl (fun z hz ↦ Set.mem_singleton_iff.mp hz ▸ zero)
    · exact Or.inr ⟨fun z hz ↦ Set.mem_singleton_iff.mp hz ▸ zero,
        arithmeticSeed_pointEndomorphismData raw ι A ψ odd desc size nt x i zero⟩
  | succ a =>
    let I := vanishingIdeal (Alg k) C
    have : I.IsPrime := top.2.1
    have cc := component (Alg k) S C (a+1) cs dim top
    obtain ⟨h,nz,deg,inside⟩ := topComponent_boundedPrincipalInSet cs dim top
    have getOpen : ∃ g : Poly (Alg k) p, g ∉ I ∧ g.totalDegree ≤ max d N ∧ points I g ⊆ S ∧
        TopWeightPiece (H) A ψ i (a+1) (points I g) := by
      by_cases hit : ∃ z ∈ points I h, (H).weightRank A ψ z i i ≠ 0
      · obtain ⟨g,ng,small,sub,piece⟩ := refineOpen k p n A ψ i odd nt size desc degree C (a+1)
          (cc.enlarge (le_max_left ..)) top.1 top.2.1 top.2.2.1 (Nat.succ_pos a) h nz
          (deg.trans (le_max_right ..)) (fun z hz ↦ cut z (inside hz)) hit
        exact ⟨g,ng,small.trans (le_max_right ..),sub.trans inside,piece⟩
      · exact ⟨h,nz,(deg.trans (le_max_right ..)).trans (le_max_left d N),inside,
          Or.inl (fun z hz ↦ not_ne_iff.mp (fun ne ↦ hit ⟨z,hz,ne⟩))⟩
    obtain ⟨g,ng,small,sub,piece⟩ := getOpen
    have closedC : zeroLocus (Alg k) I = C := top.1
    exact ⟨points I g,(points_complexity I g (closedC.symm ▸ cc) small).enlarge (le_max_right ..),sub,
      (principalComponent_affineDim top.1 top.2.1 ng).trans top.2.2.1,piece,
      closedC ▸ points_dimension I g (closedC.symm ▸ top.2.2.1) ng⟩

/-- The point stratum, the bound for the original compact ranks, and
dimension descent supply the full bounded cover from principal refinements. -/
theorem arithmeticSeed_positiveStrata_of_principalRefinements (localInput : TopWeightPrincipalRefinements (H)) :
    PositiveParameterTopWeightInput (H) := by
  classical
  intro b
  choose budget generic using arithmeticSeed_componentPiece raw ι localInput b
  let bound (j : Fin (b+1)) := (quantitativeCoverWithin j.val (j.val+1) b (budget j.val)).choose
  refine ⟨Finset.univ.sup bound,?_⟩
  intro k _ _ p n A ψ i odd nt size desc V cv _ degree _ cut
  have arity := cv.1
  let ix : Fin (b+1) := ⟨p,by omega⟩
  let P (U : Set (Vec (Alg k) p)) := U ⊆ V ∧ ∃ a : ℕ, affineDim U = a ∧ TopWeightPiece (H) A ψ i a U
  have dense (c a : ℕ) (S : Set (Vec (Alg k) p)) (sv : S ⊆ V) (cs : complexity S c)
      (dim : affineDim S = a) (C : Set (Vec (Alg k) p)) (top : topComponent S C a) :
      ∃ U, complexity U (budget p c) ∧ P U ∧ dimAtMost (C \ U) ((a : ℤ)-1) := by
    obtain ⟨U,cu,inside,du,ok,low⟩ := generic p c k n A ψ i odd nt size desc degree S C a cs dim top
      (fun z hz ↦ cut z (sv hz))
    exact ⟨U,cu,⟨inside.trans sv,a,du,ok⟩,low⟩
  have cap : dimAtMost V ((p+1 : ℕ)-1 : ℤ) := by
    simpa using dimAtMost_of_affineDim_le V ((affineDim_mono (Set.subset_univ V)).trans_eq (affineDim_univ p))
  obtain ⟨L,len,covers,parts⟩ := (quantitativeCoverWithin p (p+1) b (budget p)).choose_spec
    (Alg k) V P dense V Set.Subset.rfl cv cap
  have lim : bound ix ≤ Finset.univ.sup bound := Finset.le_sup (Finset.mem_univ ix)
  let keep := L.filter (fun U ↦ ∃ z ∈ U, (H).weightRank A ψ z i i ≠ 0)
  have mem (t : Fin keep.length) := List.mem_filter.mp (keep.get_mem t)
  have positive (t : Fin keep.length) : ∃ a : ℕ, affineDim (keep.get t) = a ∧
      (∀ z ∈ keep.get t, (H).weightRank A ψ z i i ≠ 0) ∧ Nonempty (TopWeightEndomorphismData (H) A ψ i a (keep.get t)) := by
    obtain ⟨a,dim,zero | pos⟩ := (parts _ (mem t).1).2.2
    · obtain ⟨z,hz,hit⟩ : ∃ z ∈ keep.get t, (H).weightRank A ψ z i i ≠ 0 := by simpa using (mem t).2
      exact (hit (zero z hz)).elim
    · exact ⟨a,dim,pos⟩
  refine ⟨keep.length,(List.length_filter_le ..).trans (len.trans lim),keep.get,?_,
    fun t ↦ ((parts _ (mem t).1).1).enlarge lim,?_⟩
  · ext z
    constructor
    · rintro ⟨on,hit⟩
      obtain ⟨U,lu,hz⟩ := covers z on
      have kept : U ∈ keep := List.mem_filter.mpr ⟨lu,by simpa using (show ∃ w ∈ U, (H).weightRank A ψ w i i ≠ 0 from ⟨z,hz,hit⟩)⟩
      obtain ⟨t,rfl⟩ := List.mem_iff_get.mp kept
      exact Set.mem_iUnion.mpr ⟨t,hz⟩
    · intro covered
      obtain ⟨t,hz⟩ := Set.mem_iUnion.mp covered
      exact ⟨(parts _ (mem t).1).2.1 hz,(positive t).choose_spec.2.1 z hz⟩
  · obtain ⟨B,ranks⟩ := geometricSeed_parameterRankBound (σ) ι A ψ odd size nt
    intro t
    obtain ⟨a,dim,_,data⟩ := positive t
    exact ⟨a,B,dim,fun z _ ↦ ranks z,data⟩

/-- The original `Claim.detectTopWeight` claim on the joint arithmetic realization from
its trace theorem and the positive-dimensional principal-open calculation. -/
theorem arithmeticSeed_detectTopWeight_of_principalRefinements (trace : Claim.traceAndWeights (H))
    (localInput : TopWeightPrincipalRefinements (H)) : Claim.detectTopWeight (H) :=
  arithmeticSeed_detectTopWeight_of_positive raw ι trace
    (arithmeticSeed_positiveStrata_of_principalRefinements raw ι localInput)

end DimensionGrowth
