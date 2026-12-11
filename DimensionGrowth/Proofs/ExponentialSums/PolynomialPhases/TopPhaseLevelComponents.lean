/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopSupport
public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelParameters
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedSpecialBoundary
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension

/-! The geometric exceptional frequencies of `Claim.topDegreeTwists`. A finite-fibre
output on the original constructible set need not have finite fibres
on its closure. The argument uses the dense original points on each
top-dimensional component. -/

public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {n m e : ℕ}

omit [IsAlgClosed k] in
/-- Intersecting the original set with one of its closed components
gives a dense subset there, even when the original set is not closed. -/
theorem minimalComponent_intersection_ideal (S : Set (Vec k n)) (P : Ideal (Poly k n))
    (minP : P∈(vanishingIdeal k S).minimalPrimes) : vanishingIdeal k (S∩zeroLocus k P)=P := by
  let I := vanishingIdeal k S
  let others := (I.finite_minimalPrimes_of_isNoetherianRing _).toFinset.erase P
  have index (Q : others) : Q.val∈I.minimalPrimes :=
    (I.finite_minimalPrimes_of_isNoetherianRing _).mem_toFinset.mp (Finset.mem_erase.mp Q.property).2
  have separate (Q : others) : ∃ g∈Q.val,g∉P := by
    apply not_le_iff_exists_mem_notMem.mp
    intro below
    exact (Finset.mem_erase.mp Q.property).1 (below.antisymm (minP.2 ⟨(index Q).isPrime,(index Q).le⟩ below))
  choose g inQ outP using separate
  let h := ∏ Q : others,g Q
  have outside : h∉P := fun hp ↦ by
    obtain ⟨Q,_,hQ⟩ := minP.isPrime.prod_mem_iff.mp hp
    exact outP Q hQ
  apply le_antisymm _ (fun f hf x hx ↦ hx.2 f hf)
  intro f hf
  have prod : f*h∈I := by
    intro x hx
    rw [map_mul]
    by_cases on : x∈zeroLocus k P
    · exact mul_eq_zero_of_left (hf x ⟨hx,on⟩) _
    obtain ⟨Q,minQ,below⟩ := Ideal.exists_minimalPrimes_le
      (vanishingIdeal_anti_mono (k:=k) (Set.singleton_subset_iff.mpr hx))
    have ne : Q≠P := fun same ↦ on (fun f hf ↦ (mem_vanishingIdeal_singleton_iff x f).mp (below (same ▸ hf)))
    let j : others := ⟨Q,Finset.mem_erase.mpr ⟨ne,(I.finite_minimalPrimes_of_isNoetherianRing _).mem_toFinset.mpr minQ⟩⟩
    apply mul_eq_zero_of_right
    rw [show h=∏ j,g j from rfl,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) ((mem_vanishingIdeal_singleton_iff x _).mp (below (inQ j)))
  exact (minP.isPrime.mem_or_mem (minP.le prod)).resolve_right outside

omit [IsAlgClosed k] in
private theorem topIntersection_ideal {S C : Set (Vec k n)}
    (dim : affineDim S=e) (top : topComponent S C e) : vanishingIdeal k (S∩C)=vanishingIdeal k C := by
  let P := vanishingIdeal k C
  have h := minimalComponent_intersection_ideal S P (topComponent_minimalPrime dim top)
  change vanishingIdeal k (S∩zeroLocus k (vanishingIdeal k C))=vanishingIdeal k C at h
  rw [show zeroLocus k (vanishingIdeal k C)=C from top.1] at h
  exact h

/-- Finite fibres on the constructible domain force the differences of
the outputs on each top component to span at least its dimension. -/
theorem finiteOutput_topComponent_span (S C : Set (Vec k n)) (f : Fin m → Poly k n)
    (cs : ∃ b,complexity S b) (dim : affineDim S=e) (top : topComponent S C e)
    (finite : ∀ y : Vec k m,{x | x∈S ∧ (fun i ↦ eval x (f i))=y}.Finite) :
    e≤finrank k (outputDirections (fun x i ↦ eval x (f i)) C) := by
  let U := S∩C
  let D := fun (x : Vec k n) i ↦ eval x (f i)
  have dense := topIntersection_ideal dim top
  have udim : affineDim U=e := by
    change ringKrullDim (Poly k n ⧸ vanishingIdeal k (S∩C))=_
    rw [dense]; exact top.2.2.1
  have nonempty : C.Nonempty := by
    by_contra! empty
    have prime := top.2.1
    rw [empty,vanishingIdeal_empty] at prime
    exact prime.ne_top rfl
  obtain ⟨x₀,on⟩ := nonempty
  let g := fun i ↦ f i-MvPolynomial.C (D x₀ i)
  have value (x : Vec k n) (i) : eval x (g i)=D x i-D x₀ i := by simp [g,D]
  obtain ⟨b,hb⟩ := cs
  obtain ⟨d,hd⟩ := zeroLocus_complexity (vanishingIdeal k C)
  have bounds := constructible_fibre_dimension U ⟨_,hb.inter (top.1 ▸ hd)⟩ g (e:=0) (fun y ↦
    dimAtMost_zero_of_finite ((finite (y+D x₀)).subset (fun x hx ↦ ⟨hx.1.1,funext fun i ↦
      sub_eq_iff_eq_add.mp ((value x i).symm.trans (hx.2 i))⟩)))
  have incl : (fun x i ↦ eval x (g i)) '' U ⊆ (outputDirections D C : Set (Vec k m)) := by
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.subset_span ⟨x,hx.2,x₀,on,funext (value x)⟩
  rw [udim,Nat.cast_zero,add_zero] at bounds
  exact_mod_cast (bounds.trans (affineDim_mono incl)).trans_eq (subspace_affineDim _)

/-- A positive-dimensional subset with the full dimension of S contains
a dense part of an actual top component in its closure. -/
private theorem level_topComponent {S U : Set (Vec k n)} (incl : U⊆S)
    (udim : affineDim U=e) (pos : 0<e) :
    ∃ C,topComponent S C e ∧ C⊆zeroLocus k (vanishingIdeal k U) := by
  let I := vanishingIdeal k U
  have existsLarge : ∃ P∈I.minimalPrimes,¬ringKrullDim (Poly k n ⧸ P)≤((e-1:ℕ):WithBot ℕ∞) := by
    by_contra! small
    have upper := quotientDimension_of_components I small
    change affineDim U≤_ at upper
    rw [udim] at upper
    exact (by omega : ¬e≤e-1) (by exact_mod_cast upper)
  obtain ⟨P,hP,large⟩ := existsLarge
  let _ : P.IsPrime := hP.isPrime
  let C := zeroLocus k P
  have ideal : vanishingIdeal k C=P := IsPrime.vanishingIdeal_zeroLocus P
  have dimP := finiteType_dimension_eq_trdeg (k:=k) (A:=Poly k n ⧸ P)
  have upper := ringKrullDim_le_of_surjective (Ideal.Quotient.factor hP.le) (Ideal.Quotient.factor_surjective _)
  change _≤affineDim U at upper
  rw [udim,dimP] at upper
  rw [dimP] at large
  let d := (Algebra.trdeg k (Poly k n ⧸ P)).toNat
  have le : d≤e := by exact_mod_cast upper
  have lt : ¬d≤e-1 := fun h ↦ large (by exact_mod_cast h)
  have dimC : affineDim C=e := by
    rw [affineDim,ideal,dimP]
    exact_mod_cast (show d=e by omega)
  have into : C⊆zeroLocus k I := zeroLocus_anti_mono hP.le
  refine ⟨C,⟨show zeroLocus k (vanishingIdeal k C)=C from congrArg (zeroLocus k) ideal,
    ideal.symm ▸ hP.isPrime,dimC,into.trans (zeroLocus_anti_mono (vanishingIdeal_anti_mono incl))⟩,into⟩

/-- A scalar level of full positive dimension exists exactly when the
polynomial is constant on some top geometric component of the fibre. -/
theorem fullPhaseLevel_iff_component (S : Set (Vec k n)) (P : Poly k n)
    (dim : affineDim S=e) (pos : 0<e) :
    (∃ c : k,affineDim {x | x∈S ∧ eval x P=c}=e) ↔
      ∃ C,topComponent S C e ∧ ∀ x∈C,∀ y∈C,eval x P=eval y P := by
  constructor
  · rintro ⟨c,level⟩
    let U := {x | x∈S ∧ eval x P=c}
    obtain ⟨C,top,cover⟩ := level_topComponent (S:=S) (U:=U) (fun _ h ↦ h.1) level pos
    have mem : P-MvPolynomial.C c∈vanishingIdeal k U := fun x hx ↦ by simpa using sub_eq_zero.mpr hx.2
    have constant (x) (hx : x∈C) : eval x P=c := by simpa [sub_eq_zero] using cover hx _ mem
    exact ⟨C,top,fun x hx y hy ↦ (constant x hx).trans (constant y hy).symm⟩
  · rintro ⟨C,top,fixed⟩
    obtain ⟨x,hx⟩ : C.Nonempty := by
      by_contra! empty
      have prime := top.2.1
      rw [empty,vanishingIdeal_empty] at prime
      exact prime.ne_top rfl
    let U := {y | y∈S ∧ eval y P=eval x P}
    have incl : S∩C⊆U := fun y h ↦ ⟨h.1,fixed y h.2 x hx⟩
    have dense : affineDim (S∩C)=e := by rw [affineDim,topIntersection_ideal dim top]; exact top.2.2.1
    exact ⟨eval x P,((affineDim_mono (show U⊆S from fun _ h ↦ h.1)).trans_eq dim).antisymm (dense ▸ affineDim_mono incl)⟩

end DimensionGrowth
