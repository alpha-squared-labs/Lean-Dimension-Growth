/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveTranslations
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! On a line-free affine curve in large characteristic only finitely many
translations have a positive-dimensional overlap. An infinite overlap
between two irreducible components identifies the entire translated components. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {n d : ℕ}

/-- Affine dimension at most zero implies finiteness over the actual field.
Each coordinate satisfies a nonzero univariate polynomial. -/
theorem fourPolar_finite_of_dimZero (S : Set (Vec k n)) (low : dimAtMost S 0) : S.Finite := by
  choose f nz van using fun i : Fin n ↦ coordinate_equation_of_dimension S low (by decide : 0<1) (fun _ ↦ i)
  let P (i) := uniqueAlgEquiv k (Fin 1) (f i)
  have nonzero (i) : P i≠0 := (map_ne_zero_iff _ (uniqueAlgEquiv k (Fin 1)).injective).mpr (nz i)
  let G (i) := (P i).roots.toFinset
  apply (Fintype.piFinset G).finite_toSet.subset
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (nonzero i)).mpr ?_)
  change (P i).eval (x i)=0
  exact (eval₂_const_uniqueAlgEquiv (R:=k) (σ:=Fin 1) (φ:=RingHom.id k) (f:=f i) (a:=x i)).trans (van i x hx)

private theorem infiniteSubset_dense_in_curve [IsAlgClosed k] (C U : Set (Vec k n))
    (prime : (vanishingIdeal k C).IsPrime) (dim : affineDim C≤1) (sub : U⊆C)
    (inf : U.Infinite) : vanishingIdeal k U=vanishingIdeal k C := by
  let I := vanishingIdeal k C
  let J := vanishingIdeal k U
  have le : I≤J := vanishingIdeal_anti_mono sub
  by_contra ne
  obtain ⟨f,inside,outside⟩ := Set.not_subset.mp (show ¬J≤I from fun rev ↦ ne (le_antisymm rev le))
  let _ : I.IsPrime := prime
  have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor le) (Ideal.Quotient.factor_surjective _)
    (mem_nonZeroDivisors_of_ne_zero (show Ideal.Quotient.mk I f≠0 from fun h ↦ outside (Ideal.Quotient.eq_zero_iff_mem.mp h)))
    (show Ideal.Quotient.factor le (Ideal.Quotient.mk I f)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr inside)
  change affineDim U+1≤affineDim C at drop
  have bound := drop.trans dim
  have large := dimAtMost_of_affineDim_le (d:=1) U ((affineDim_mono sub).trans dim)
  apply inf (fourPolar_finite_of_dimZero U ?_)
  rcases large with empty|⟨e,eq,_⟩
  · exact Or.inl empty
  · rw [eq] at bound
    have small : e+1≤1 := by exact_mod_cast bound
    exact Or.inr ⟨e,eq,by omega⟩

private theorem curveInfiniteOverlap [IsAlgClosed k] (A B : Set (Vec k n)) (t : Vec k n)
    (algebraic : algebraicSet B) (prime : (vanishingIdeal k A).IsPrime) (dim : affineDim A≤1)
    (inf : (A ∩ {x | x+t∈B}).Infinite) : ∀ x∈A,x+t∈B := by
  let U := A ∩ {x | x+t∈B}
  have dense := infiniteSubset_dense_in_curve A U prime dim Set.inter_subset_left inf
  intro x hx
  rw [←show zeroLocus k (vanishingIdeal k B)=B from algebraic]
  intro f hf
  have mem : affineTranslate t f∈vanishingIdeal k U := fun z hz ↦ by
    change eval z (affineTranslate t f)=0
    rw [affineTranslate_eval];exact hf _ hz.2
  have full := (dense ▸ mem : affineTranslate t f∈vanishingIdeal k A) x hx
  change eval x (affineTranslate t f)=0 at full
  rwa [affineTranslate_eval] at full

/-- A nonempty algebraic affine set has a finite cover by nonempty irreducible
closed sets, with inclusion in the original coordinates. -/
private theorem curveClosedComponentCover [IsAlgClosed k] (S : Set (Vec k n)) (closed : algebraicSet S) :
    ∃ (r : ℕ) (C : Fin r → Set (Vec k n)),
      (∀ i,algebraicSet (C i) ∧ (vanishingIdeal k (C i)).IsPrime ∧ (C i).Nonempty ∧ C i⊆S) ∧
      ∀ x∈S,∃ i,x∈C i := by
  let I := vanishingIdeal k S
  let P := I.minimalPrimes
  let _ := (I.finite_minimalPrimes_of_isNoetherianRing).fintype
  let e := (Fintype.equivFin P).symm
  let C (i : Fin (Fintype.card P)) := zeroLocus k (e i).1
  have spec (i) : vanishingIdeal k (C i)=(e i).1 :=
    (vanishingIdeal_zeroLocus_eq_radical (K:=k) _).trans (e i).2.isPrime.isRadical.radical
  refine ⟨_,C,fun i ↦ ⟨by change zeroLocus k (vanishingIdeal k (C i))=C i;rw [spec],
    (spec i).symm ▸ (e i).2.isPrime,?_,?_⟩,?_⟩
  · apply Set.ne_empty_iff_nonempty.mp
    intro empty
    have h := spec i
    rw [empty,vanishingIdeal_empty] at h
    exact (e i).2.isPrime.ne_top h.symm
  · rw [←show zeroLocus k I=S from closed]
    exact zeroLocus_anti_mono (e i).2.le
  · intro x hx
    obtain ⟨Q,hQ,below⟩ := Ideal.exists_minimalPrimes_le
      (vanishingIdeal_anti_mono (k:=k) (Set.singleton_subset_iff.mpr hx))
    let q : P := ⟨Q,hQ⟩
    refine ⟨e.symm q,?_⟩
    change x∈zeroLocus k (e (e.symm q)).1
    rw [e.apply_symm_apply]
    exact fun g hg ↦ (mem_vanishingIdeal_singleton_iff x g).mp (below hg)

/-- For a line-free bounded-degree affine curve, all differences except
finitely many have finite geometric fibres. Lower-dimensional components
are allowed, as are intersections of components. -/
theorem fourPolar_curveInfiniteTranslations_finite [IsAlgClosed k] {ι : Type*}
    (F : ι → Poly k n) (deg : ∀ i,(F i).totalDegree≤d) (large : d<ringChar k)
    (S : Set (Vec k n)) (closed : algebraicSet S) (dim : affineDim S≤1)
    (on : ∀ x∈S,∀ i,eval x (F i)=0)
    (lineFree : ∀ x v : Vec k n,v≠0 → ¬∀ (t : k) i,eval (x+t • v) (F i)=0) :
    {t : Vec k n | (S ∩ {x | x-t∈S}).Infinite}.Finite := by
  obtain ⟨r,C,properties,cover⟩ := curveClosedComponentCover S closed
  obtain ⟨T,_,incl⟩ := fourPolar_curveComponentTranslates F deg large lineFree C
    (fun i ↦ (properties i).2.2.1) (fun i x hx ↦ on x ((properties i).2.2.2 hx))
  apply T.finite_toSet.subset
  intro t ht
  let piece (i j : Fin r) := C i ∩ {x | x-t∈C j}
  obtain ⟨i,j,inf⟩ : ∃ i j,(piece i j).Infinite := by
    by_contra! finite
    apply ht ((Set.finite_iUnion (fun i ↦ Set.finite_iUnion (finite i))).subset ?_)
    intro x hx
    obtain ⟨i,hi⟩ := cover x hx.1
    obtain ⟨j,hj⟩ := cover _ hx.2
    exact Set.mem_iUnion_of_mem i (Set.mem_iUnion_of_mem j ⟨hi,hj⟩)
  have dimC (i) := (affineDim_mono (properties i).2.2.2).trans dim
  have down := curveInfiniteOverlap (C i) (C j) (-t) (properties j).1 (properties i).2.1 (dimC i)
    (by simpa only [←sub_eq_add_neg] using inf)
  have rev : (C j ∩ {y | y+t∈C i}).Infinite := by
    intro finite
    have maps : Set.MapsTo (fun x ↦ x-t) (piece i j) (C j ∩ {y | y+t∈C i}) := by
      intro x hx
      exact ⟨hx.2,by simpa only [Set.mem_ofPred_eq,sub_add_cancel] using hx.1⟩
    exact inf (finite.of_injOn maps (sub_left_injective.injOn))
  have up := curveInfiniteOverlap (C j) (C i) t (properties i).1 (properties j).2.1 (dimC j) rev
  apply incl j i
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩;exact up y hy
  · intro hx
    exact ⟨x-t,by simpa [sub_eq_add_neg] using down x hx,sub_add_cancel x t⟩

end DimensionGrowth
