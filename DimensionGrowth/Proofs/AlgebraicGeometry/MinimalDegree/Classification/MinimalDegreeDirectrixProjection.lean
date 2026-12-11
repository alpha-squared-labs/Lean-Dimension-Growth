/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeScrollPlanes
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollDirectrixQuadraticTests
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeProjectionNormals
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientSpanDegreeBound
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! In an actual inner projection of a nonlinear integral variety of
minimal degree, a transverse exceptional plane can occur only on the
cubic scroll with positive blocks of degrees one and two. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth
namespace ScrollBlocks

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n r d c : ℕ}

omit [CharZero k] in
private theorem spanningCone_not_contains_fullPlane {m : ℕ} {S : Set (Vec k m)}
    (cl : closedCone S) (pr : (vanishingIdeal k S).IsPrime) (sp : Submodule.span k S=⊤)
    (dim : affineDim S=↑(d+1)) (wide : d+1<m) (U : Submodule k (Vec k m))
    (rank : finrank k U=d+1) (inside : (U : Set (Vec k m))⊆S) : False := by
  let I := vanishingIdeal k S
  let J := vanishingIdeal k (U : Set (Vec k m))
  have le : I≤J := vanishingIdeal_anti_mono inside
  have eq : I=J := by
    by_contra ne
    obtain ⟨g,hg,ng⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne le ne)
    let _ : I.IsPrime := pr
    have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor le) (Ideal.Quotient.factor_surjective _)
      (mem_nonZeroDivisors_of_ne_zero (fun h ↦ ng (Ideal.Quotient.eq_zero_iff_mem.mp h)))
      (show Ideal.Quotient.factor le (Ideal.Quotient.mk I g)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hg)
    change affineDim (U : Set (Vec k m))+1≤affineDim S at drop
    rw [subspace_affineDim,rank,dim] at drop
    exact (by exact_mod_cast Nat.not_succ_le_self (d+1) : ¬((d+1:ℕ) : WithBot ℕ∞)+1≤(d+1:ℕ)) drop
  have su : S=(U : Set (Vec k m)) := cl.1.symm.trans ((congrArg (zeroLocus k) eq).trans (subspace_zeroLocus U))
  have top : U=⊤ := by simpa only [su,Submodule.span_eq] using sp
  rw [top,finrank_top,finrank_fin_fun] at rank
  omega

/-- A nonruling exceptional plane of an inner projection forces the long
block to have degree exactly two. The hypothesis on the exceptional space
uses its actual projected tangent subspace in the original coordinates. -/
theorem innerProjection_directrix_degree {S : Set (Vec k (n+1))} (cl : closedCone S)
    (pr : (vanishingIdeal k S).IsPrime) (sp : Submodule.span k S=⊤) (deg : coneDegree S d (c+2))
    (size : d+c+1=n) (p : Vec k (n+1)) (on : p∈S) (nv : ∃ x∈S,∃ t : k,x+t • p∉S)
    (T : Vec k (n+1) →ₗ[k] Vec k n) (onto : Function.Surjective T) (ker : T.ker=k ∙ p)
    (a : Fin r → ℕ) (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k))
    (repr : zeroLocus k (vanishingIdeal k (T '' S))=zeroLocus k (vanishingIdeal k (scrollParameters a L)))
    (i j : Fin r) (one : a i=1) (long : 2≤a j) (others : ∀ h, h≠i → h≠j → a h=0)
    (directrix : (curveConeTangent (vanishingIdeal k S) p).map T=(((LinearMap.proj j).comp L.toLinearMap).ker))
    (inImage : ((curveConeTangent (vanishingIdeal k S) p).map T : Set (Vec k n)) ⊆
      zeroLocus k (vanishingIdeal k (T '' S))) : a j=2 := by
  classical
  by_contra ne
  have large : 3≤a j := by omega
  let U := curveConeTangent (vanishingIdeal k S) p
  let W := U.map T
  obtain ⟨R,right⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (y) : T (R y)=y := DFunLike.congr_fun right y
  let N := innerProjectionNormal S p R
  let Q (q : coneQuadrics S) := linearPullback R q.val
  have range : N.range=W.dualAnnihilator := minimalDegree_innerProjection_normalRange cl pr sp deg size p on nv T R split ker
  have wk (y : Vec k n) : y∈W ↔ L y j=0 := by change y∈(curveConeTangent _ _).map T ↔ _; rw [directrix]; rfl
  have ann (q : coneQuadrics S) (y) (hy : L y j=0) : N q y=0 := by
    apply (Submodule.mem_dualAnnihilator _).mp (range ▸ LinearMap.mem_range_self N q) y ((wk y).mpr hy)
  have get (h : Fin (a j+1)) : ∃ q : coneQuadrics S, ∀ y, N q y=L y j h := by
    let f := ((LinearMap.proj h).comp (LinearMap.proj j)).comp L.toLinearMap
    have mem : f∈W.dualAnnihilator := (Submodule.mem_dualAnnihilator _).mpr fun y hy ↦ congrFun ((wk y).mp hy) h
    obtain ⟨q,eq⟩ := range.symm ▸ mem
    exact ⟨q,DFunLike.congr_fun eq⟩
  obtain ⟨first,hf⟩ := get 0
  obtain ⟨last,hl⟩ := get (Fin.last (a j))
  have ij : i≠j := fun e ↦ by rw [e] at one; omega
  have short (h : Fin r) (hj : h≠j) : a h≤1 := by
    by_cases eq : h=i
    · simp [eq,one]
    · simp [others h eq hj]
  have sub (x : Vec k n) (hx : L x j=0) : x∈zeroLocus k (vanishingIdeal k (scrollParameters a L)) :=
    repr ▸ inImage ((wk x).mpr hx)
  have vanish (q : coneQuadrics S) (y) (hy : y∈W) : eval y (Q q)=0 := by
    apply directrix_numerators_extend a L i j ij one sub _ _ y ((wk y).mp hy)
    intro t u zero
    apply directrix_finite_numerators a L j large short Q
      (fun z ↦ (homogeneous_linearPullback R z.property.1).totalDegree_le) N first last hf hl ann _ u zero t q
    intro f g z hz
    exact innerProjectionNormal_cross p on T R split ker f g (repr ▸ zeroLocus_vanishingIdeal_le _ hz)
  have inside : (U : Set (Vec k (n+1)))⊆S := by
    intro x hx
    apply (minimalDegree_quadricLocus (c:=c+1) cl pr sp deg (by omega) x).mpr
    intro q
    have diff : x-R (T x)∈T.ker := by rw [LinearMap.mem_ker,map_sub,split,sub_self]
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (ker ▸ diff)
    have recover : R (T x)+t • p=x := by rw [ht]; abel
    have member : T x∈W := ⟨x,hx,rfl⟩
    rw [←recover,innerProjectionNormal_graph p on R q]
    exact (show eval (T x) (Q q)+t*N q (T x)=0 by rw [vanish q _ member,ann q _ ((wk _).mp member),mul_zero,add_zero])
  exact spanningCone_not_contains_fullPlane cl pr sp
    (coneDimension_of_dimDegree _ (spanningCone_projectiveIdeal cl pr sp (by omega)) deg)
    (by omega) U (minimalDegree_nonvertex_tangent cl pr sp deg (by omega) (by omega) on nv) inside

end ScrollBlocks
end DimensionGrowth
