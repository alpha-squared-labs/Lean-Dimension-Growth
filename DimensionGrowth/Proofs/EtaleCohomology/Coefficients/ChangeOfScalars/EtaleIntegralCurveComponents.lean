/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierSmoothCurveOrder
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.Clopen
public import TauCeti.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Limits

/-! The connected components of a finite étale cover of a smooth affine curve
are integral. Over a connected base each component is a finite étale surjection. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/- The two topological arguments below are adapted from the Tau Ceti
contributors' Topology/ConnectedComponents.lean, Apache 2.0. -/
private theorem closedFamily_clopen {T I : Type*} [TopologicalSpace T] [Finite I] {Z : I → Set T}
    (closed : ∀ i, IsClosed (Z i)) (disj : Pairwise (fun i j ↦ Disjoint (Z i) (Z j)))
    (cover : ⋃ i, Z i = Set.univ) (i : I) : IsClopen (Z i) := by
  refine ⟨closed i, ?_⟩
  rw [← isClosed_compl_iff, Set.compl_eq_univ_sdiff, ← cover, Set.iUnion_sdiff]
  refine isClosed_iUnion_of_finite fun j ↦ ?_
  rcases eq_or_ne j i with rfl | ne
  · simp
  · simpa only [(disj ne).sdiff_eq_left] using closed j

theorem finiteCurveConnectedComponents_finite {T : Type*} [TopologicalSpace T] [NoetherianSpace T] :
    Finite (ConnectedComponents T) := by
  let C : Set (ConnectedComponents T) := ⋃ Z ∈ irreducibleComponents T, ConnectedComponents.mk '' Z
  have fin : C.Finite := (NoetherianSpace.finite_irreducibleComponents (α := T)).biUnion fun Z hZ ↦
    Set.Subsingleton.finite <| by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [ConnectedComponents.coe_eq_coe']
      exact hZ.1.isConnected.isPreconnected.subset_connectedComponent hy hx
  have eq : C = Set.univ := Set.eq_univ_of_forall fun c ↦ by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    exact Set.mem_biUnion (irreducibleComponent_mem_irreducibleComponents x) ⟨x,mem_irreducibleComponent,rfl⟩
  exact Finite.of_finite_univ (eq ▸ fin)

/-- A connected Noetherian affine scheme whose local rings at maximal ideals
are domains has a domain for its ring of functions. -/
theorem domain_of_connected_maximalLocalizations (R : Type*) [CommRing R] [IsNoetherianRing R]
    [ConnectedSpace (PrimeSpectrum R)] (loc : ∀ (m : Ideal R) [m.IsMaximal], IsDomain (Localization.AtPrime m)) :
    IsDomain R := by
  classical
  have : _root_.IsReduced R := isReduced_ofLocalizationMaximal R fun m _ ↦
    letI := loc m
    inferInstance
  have : Finite (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  let Z (i : minimalPrimes R) := PrimeSpectrum.zeroLocus (i.val : Set R)
  have disj : Pairwise (fun i j ↦ Disjoint (Z i) (Z j)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro x hi hj
    have cop := TauCeti.isCoprime_of_mem_minimalPrimes_of_isDomain_localization loc i.property j.property
      (fun e ↦ ne (Subtype.ext e))
    exact x.isPrime.ne_top (top_unique ((Ideal.isCoprime_iff_sup_eq.mp cop) ▸ (sup_le hi hj)))
  have cover : ⋃ i, Z i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨q,hq,hx⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := x.asIdeal) bot_le
    exact Set.mem_iUnion.mpr ⟨⟨q,hq⟩,hx⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  obtain ⟨q,hq,_⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := x.asIdeal) bot_le
  let i : minimalPrimes R := ⟨q,hq⟩
  have cl := closedFamily_clopen (Z := Z)
    (fun j ↦ PrimeSpectrum.isClosed_zeroLocus _) disj cover i
  have all := cl.eq_univ ⟨⟨q,hq.1.1⟩,by change q ≤ q; exact le_rfl⟩
  have le : q ≤ nilradical R := (PrimeSpectrum.zeroLocus_eq_univ_iff _).mp all
  rw [nilradical_eq_bot_iff.mpr ‹_root_.IsReduced R›] at le
  have eq : q = ⊥ := le_antisymm le bot_le
  have : (⊥ : Ideal R).IsPrime := eq ▸ hq.1.1
  exact IsDomain.of_bot_isPrime R

/-- A connected affine smooth relative curve over an arbitrary field is integral. -/
theorem smoothAffineConnectedCurve_integral {k : Type} [Field k] {X : Scheme.{0}} [IsAffine X]
    [ConnectedSpace X] (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] : IsIntegral X := by
  have := SmoothOfRelativeDimension.smooth 1 f
  let R := Γ(X, ⊤)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨⊤,isAffineOpen_top X⟩
  have : ConnectedSpace (PrimeSpectrum R) := X.isoSpec.schemeIsoToHomeo.connectedSpace_iff.mp inferInstance
  let g := X.isoSpec.inv ≫ f
  have : SmoothOfRelativeDimension 1 g := inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (X.isoSpec.inv ≫ f))
  have : IsDomain R := domain_of_connected_maximalLocalizations R fun m _ ↦ by
    let x : PrimeSpectrum R := ⟨m,inferInstance⟩
    have cl : IsClosed {x} := x.isClosed_singleton_iff_isMaximal.mpr inferInstance
    obtain ⟨dom,_⟩ := smoothCurve_closedPoint_domain_dvr g x cl
    have : IsDomain ((structurePresheafInCommRingCat R).stalk x) := dom
    let equiv := StructureSheaf.stalkIso R x
    exact equiv.injective.isDomain equiv.toRingHom
  exact isIntegral_of_isAffine_of_isDomain X

/-- A finite disjoint cover of the entire source by integral open subschemes,
each finite étale and surjective onto the base. -/
structure IntegralEtaleComponentFamily {V U : Scheme.{0}} (p : V ⟶ U) where
  ι : Type
  finite : Finite ι
  opens : ι → V.Opens
  disjoint : Pairwise (fun i j ↦ Disjoint (opens i) (opens j))
  cover : ⨆ i, opens i = ⊤
  closed : ∀ i, IsClosedImmersion (opens i).ι
  integral : ∀ i, IsIntegral (opens i).toScheme
  isFinite : ∀ i, IsFinite ((opens i).ι ≫ p)
  etale : ∀ i, Etale ((opens i).ι ≫ p)
  surjective : ∀ i, Function.Surjective ((opens i).ι ≫ p)

/-- The canonical coproduct map in schemes is an isomorphism, with its
component maps the original open immersions. -/
theorem IntegralEtaleComponentFamily.isIso_coproduct {V U : Scheme.{0}} {p : V ⟶ U}
    (F : IntegralEtaleComponentFamily p) :
    IsIso (Limits.Sigma.desc (fun i ↦ (F.opens i).ι)) := by
  let cocone := Limits.Cofan.mk V (fun i ↦ (F.opens i).ι)
  apply (Limits.Cofan.nonempty_isColimit_iff_isIso_sigmaDesc cocone).mp
  apply nonempty_isColimit_cofanMk_of
  · simpa only [Scheme.Opens.opensRange_ι] using F.cover
  · intro i j ne
    simpa only [Function.onFun_apply,Scheme.Opens.opensRange_ι] using F.disjoint ne

/-- The quotient by connected components supplies the integral component
family of any finite étale cover of a connected smooth affine curve. -/
def finiteEtaleCurveComponents {k : Type} [Field k] {V U : Scheme.{0}} [IsAffine U] [PreconnectedSpace U]
    (p : V ⟶ U) [IsFinite p] [Etale p] (g : U ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 g] :
    IntegralEtaleComponentFamily p := by
  have := SmoothOfRelativeDimension.smooth 1 g
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (p ≫ g)
  have : IsAffine V := isAffine_of_isAffineHom p
  have : IsNoetherian V := {}
  have : Finite (ConnectedComponents V) := finiteCurveConnectedComponents_finite
  let W (i : ConnectedComponents V) : V.Opens :=
    ⟨ConnectedComponents.mk ⁻¹' {i}, (isOpen_discrete {i}).preimage ConnectedComponents.continuous_coe⟩
  have closed (i) : IsClosedImmersion (W i).ι :=
    (W i).isClosedImmersion_ι_iff.mpr ((isClosed_singleton : IsClosed {i}).preimage ConnectedComponents.continuous_coe)
  have conn (i) : ConnectedSpace (W i).toScheme := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe i
    apply isConnected_iff_connectedSpace.mp
    change _root_.IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
    rw [connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  refine ⟨ConnectedComponents V, inferInstance, W, ?_, ?_, closed, ?_, fun _ ↦ inferInstance, fun _ ↦ inferInstance, ?_⟩
  · intro i j ne
    exact Opens.coe_disjoint.mp (Set.disjoint_left.mpr (fun x (hi : ConnectedComponents.mk x = i)
      (hj : ConnectedComponents.mk x = j) ↦ ne (hi.symm.trans hj)))
  · exact eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨ConnectedComponents.mk x,rfl⟩
  · intro i
    let h := (W i).ι ≫ p
    have : IsAffine (W i).toScheme := isAffine_of_isAffineHom h
    have : SmoothOfRelativeDimension 1 (h ≫ g) := inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (h ≫ g))
    exact smoothAffineConnectedCurve_integral (h ≫ g)
  · intro i
    let h := (W i).ι ≫ p
    have cl : IsClopen (Set.range h) := ⟨h.isClosedMap.isClosed_range, h.isOpenMap.isOpen_range⟩
    exact Set.range_eq_univ.mp (cl.eq_univ (Set.range_nonempty h))

end DimensionGrowth.EtaleCompactSections
