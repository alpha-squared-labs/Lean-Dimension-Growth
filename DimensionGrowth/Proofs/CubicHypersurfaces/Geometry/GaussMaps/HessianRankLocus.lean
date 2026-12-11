/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.DivisorialCubicSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Statements.Local
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.GradedAlgebra.Radical
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Nullstellensatz

/-! The diagonal cuts the bilinear Hessian incidence in the singular cone.
Cutting each conical component at the origin bounds the total dimension;
the fibre over a displacement is the full linear kernel of its Hessian. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Euler's identities identify the diagonal with the cubic singular cone
over any field in which two and three are nonzero. -/
theorem cubicHessian_diagonal_iff {F : Poly k n} (hom : F.IsHomogeneous 3)
    (h2 : (2:k) ≠ 0) (h3 : (3:k) ≠ 0) (x : Vec k n) :
    (hessian F x) *ᵥ x = 0 ↔ x ∈ singularCone F := by
  rw [cubicHessian_mul_self hom]
  constructor
  · intro zero
    have grad := (smul_eq_zero.mp zero).resolve_left h2
    have entries (i) : eval x (pderiv i F) = 0 := congrFun grad i
    have eq := congrArg (eval x) hom.sum_X_mul_pderiv
    simp only [map_sum,map_mul,entries,mul_zero,Finset.sum_const_zero,nsmul_eq_mul,map_natCast] at eq
    exact ⟨(mul_eq_zero.mp eq.symm).resolve_left h3,entries⟩
  · intro hx
    rw [show gradientAt F x = 0 from funext hx.2,smul_zero]

private def hessianPairEquation (F : Poly k n) (i : Fin n) : Poly k (n+n) :=
  ∑ j, rename (Fin.castAdd n) (pderiv i (pderiv j F)) * X (j.natAdd n)

def hessianKernelPairs (F : Poly k n) : Set (Vec k (n+n)) :=
  {z | (hessian F (front z)) *ᵥ (back z) = 0}

private theorem hessianPairEquation_eval (F : Poly k n) (z : Vec k (n+n)) (i : Fin n) :
    eval z (hessianPairEquation F i) = ((hessian F (front z)) *ᵥ (back z)) i := by
  simp [hessianPairEquation,hessian,Matrix.mulVec,dotProduct,eval_rename,Function.comp_def,back]
  rfl

private def hessianPairChart (F : Poly k n) : Chart k (n+n) := ⟨List.ofFn (hessianPairEquation F),[]⟩

private theorem hessianPairChart_carrier (F : Poly k n) : (hessianPairChart F).carrier = hessianKernelPairs F := by
  ext z
  simp [hessianPairChart,Chart.carrier,hessianPairEquation_eval,
    hessianKernelPairs, funext_iff]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Each component meets the diagonal at the origin. The `n` diagonal
linear forms cut it by at most `n`, and the resulting set is contained
in the diagonal copy of the singular cone. -/
theorem hessianKernelPairs_dimension [IsAlgClosed k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (h2 : (2:k) ≠ 0) (h3 : (3:k) ≠ 0) :
    affineDim (hessianKernelPairs F) ≤ affineDim (singularCone F) + n := by
  let J := Ideal.span (Set.range (hessianPairEquation F))
  let I := vanishingIdeal k (hessianKernelPairs F)
  have locus : zeroLocus k J = hessianKernelPairs F := by
    rw [show J = Ideal.span _ from rfl,zeroLocus_span]
    ext z
    change (∀ g ∈ Set.range (hessianPairEquation F), aeval z g = 0) ↔ (hessian F (front z)) *ᵥ back z = 0
    simp only [Set.forall_mem_range,aeval_eq_eval,hessianPairEquation_eval,funext_iff,Pi.zero_apply]
  have hid : I = J.radical := by
    change vanishingIdeal k (hessianKernelPairs F) = _
    rw [← locus,vanishingIdeal_zeroLocus_eq_radical]
  have homogeneous : J.IsHomogeneous (homogeneousSubmodule (Fin (n+n)) k) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩
    refine ⟨2,IsHomogeneous.sum _ _ _ (fun j _ ↦ ?_)⟩
    exact (IsHomogeneous.rename_isHomogeneous (f := Fin.castAdd n)
      (show (pderiv i (pderiv j F)).IsHomogeneous 1 from hom.pderiv.pderiv)).mul (isHomogeneous_X k _)
  let M := vanishingIdeal k ({0} : Set (Vec k (n+n)))
  let D (i : Fin n) : Poly k (n+n) := X (i.castAdd n) - X (i.natAdd n)
  have atZero (i) : D i ∈ M := (mem_vanishingIdeal_singleton_iff _ _).mpr (by simp [D])
  apply quotientDimension_of_components I
  intro P hp
  have homP := homogeneous_minimal_prime (hid.symm ▸ homogeneous.radical) hp
  have through : P ≤ M := by
    intro g hg
    apply (mem_vanishingIdeal_singleton_iff _ _).mpr
    change eval 0 g = 0
    rw [eval_zero]
    by_contra nz
    have mem := homogeneousComponent_mem_of_mem homP hg 0
    rw [homogeneousComponent_zero] at mem
    exact hp.isPrime.ne_top (P.eq_top_of_isUnit_mem mem ((isUnit_iff_ne_zero.mpr nz).map C))
  obtain ⟨Q,hQ,leQ,cuts,bd⟩ := successiveCuts_dimension M (List.ofFn D)
    (fun g hg ↦ by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg; exact atZero i) P hp.isPrime through
  let V := zeroLocus k Q
  let L : Vec k (n+n) →ₗ[k] Vec k n := LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd n)
  let Δ : Vec k n →ₗ[k] Vec k (n+n) := LinearMap.pi fun j ↦ LinearMap.proj (Fin.append id id j)
  have same (z) (hz : z ∈ V) : front z = (back z : Vec k n) := by
    funext i
    have van := hz _ (cuts _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    change z (i.castAdd n) = z (i.natAdd n)
    exact sub_eq_zero.mp (by simpa only [D,aeval_def,eval₂_sub,eval₂_X] using van)
  have inside (z) (hz : z ∈ V) : (hessian F (front z)) *ᵥ (back z) = 0 := by
    apply locus.le
    exact zeroLocus_anti_mono ((show J ≤ J.radical from Ideal.le_radical).trans (hid ▸ hp.le.trans leQ)) hz
  have dim := linearImage_dimension_le (singularCone F) V L Δ (fun z hz ↦
    (cubicHessian_diagonal_iff hom h2 h3 _).mp (by
      change (hessian F (front z)) *ᵥ front z = 0
      exact (same z hz).symm ▸ inside z hz))
    (fun z hz ↦ by
      funext j
      cases j using Fin.addCases with
      | left j => simp [L, Δ]
      | right j => simpa [L, Δ, front, back, -Fin.natAdd_eq_addNat] using congrFun (same z hz) j)
  change ringKrullDim (Poly k (n+n) ⧸ vanishingIdeal k (zeroLocus k Q)) ≤ _ at dim
  rw [IsPrime.vanishingIdeal_zeroLocus] at dim
  rw [List.length_ofFn] at bd
  exact bd.trans (add_le_add_left dim n)

/-- A total dimension bound on the Hessian kernel incidence gives a
dimension bound on every Hessian rank stratum by rank-nullity. -/
theorem hessianRankLocus_of_pairs [IsAlgClosed k] {F : Poly k n} {e : ℕ}
    (bound : affineDim (hessianKernelPairs F) ≤ ↑(e+n)) (r : ℕ) :
    dimAtMost {h | (hessian F h).rank ≤ r} ((e+r : ℕ) : ℤ) := by
  let S := {h | (hessian F h).rank ≤ r}
  apply dimAtMost_of_affineDim_le
  by_cases hr : n≤r
  · exact ((affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ n)).trans
      (by exact_mod_cast (show n≤e+r by omega))
  let d := e+r
  let s := n-r-1
  have total : d+(s+1) = e+n := by dsimp [d,s]; omega
  obtain ⟨b,hb⟩ := (hessianPairChart F).exists_bound
  obtain ⟨_, large⟩ := largeFibreCover n n (n+n+b+1) d s
  obtain ⟨Y,_,dy,cover⟩ := large k _ ((hessianPairChart_carrier F) ▸ Chart.complexity_carrier hb)
    (dimAtMost_of_affineDim_le _ (by simpa only [total] using bound))
  have sub : S ⊆ Y := by
    intro h low
    apply cover
    let A := (hessian F h).mulVecLin
    have eq : {u | Fin.append h u ∈ hessianKernelPairs F} = (LinearMap.ker A : Set (Vec k n)) := by
      ext u
      have head : front (Fin.append h u) = h := funext (Fin.append_left h u)
      have tailEq : back (Fin.append h u) = u := funext (Fin.append_right h u)
      simp only [hessianKernelPairs, Set.mem_ofPred_eq, head, tailEq]
      rfl
    intro small
    change dimAtMost {u | Fin.append h u ∈ hessianKernelPairs F} s at small
    rw [eq] at small
    have thin := affineDim_le_of_dimAtMost small
    rw [subspace_affineDim] at thin
    have smallRank : finrank k (LinearMap.ker A) ≤ s := by exact_mod_cast thin
    have ranks := A.finrank_range_add_finrank_ker
    rw [finrank_fin_fun, show finrank k (LinearMap.range A) = (hessian F h).rank from Matrix.finrank_range_mulVecLin _] at ranks
    change (hessian F h).rank ≤ r at low
    dsimp [s] at smallRank
    omega
  exact (affineDim_mono sub).trans (affineDim_le_of_dimAtMost dy)

/-- Hessian rank at most `r` has codimension at least `c+1-r`, where
the cubic singular cone has dimension `e` and `c+e+1=n`. -/
theorem hessianRankLocus_codim [IsAlgClosed k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (h2 : (2:k) ≠ 0) (h3 : (3:k) ≠ 0) {e c : ℕ} (dim : affineDim (singularCone F) = e)
    (cod : c+e+1 = n) (r : ℕ) : codimAtLeast {h | (hessian F h).rank ≤ r} (c+1-r) := by
  let S := {h | (hessian F h).rank ≤ r}
  refine Or.inr ⟨by omega,?_⟩
  by_cases hr : c+1 ≤ r
  · rw [Nat.sub_eq_zero_of_le hr,Nat.sub_zero]
    exact (affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ n)
  have bound := hessianKernelPairs_dimension hom h2 h3
  rw [dim,←Nat.cast_add] at bound
  rw [show n-(c+1-r)=e+r by omega]
  exact affineDim_le_of_dimAtMost (hessianRankLocus_of_pairs bound r)

/-- In singular codimension `c`, the geometric Hessian rank-at-most-`r` locus has codimension at
least `c+1-r`. -/
theorem geometricHessianRank_codim {K : Type} [Field K] [CharZero K] {F : Poly K n} {c : ℕ}
    (hom : F.IsHomogeneous 3) (sing : singularCodim F c) (r : ℕ) :
    codimAtLeast {h | (hessian (geometric F) h).rank ≤ r} (c+1-r) := by
  obtain ⟨e,dim,cod⟩ := sing
  exact hessianRankLocus_codim (hom.map _) (by norm_num) (by norm_num) dim cod r

end DimensionGrowth
