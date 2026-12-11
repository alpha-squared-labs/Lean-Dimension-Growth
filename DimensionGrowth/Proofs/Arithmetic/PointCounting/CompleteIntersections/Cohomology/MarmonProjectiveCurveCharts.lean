/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonCompleteIntersectionConnected
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveGeometricPoints
import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierSmoothTopDimension
import all DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveSmoothness
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveComponents

/-! A normalized affine coordinate chart on a smooth complete-intersection
curve is integral. Its complement is finite in each of the normalized
coordinate charts of the original homogeneous equations. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization Projectivization
namespace DimensionGrowth.Marmon
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- The affine representatives with one specified coordinate equal to one. -/
def coordinateSlice {K : Type} [Field K] {n r : ℕ} (fs : Fin r → Poly K n) (j : Fin n) : Set (Vec K n) :=
  {x | x ∈ locus fs ∧ x j = 1}

theorem coordinateSlice_locus {K : Type} [Field K] {n r : ℕ} (fs : Fin r → Poly K n) (j : Fin n) :
    coordinateSlice fs j = locus (Fin.snoc fs (X j - 1)) := by
  ext x
  simp [coordinateSlice, locus, Fin.forall_iff_succAbove (Fin.last r), sub_eq_zero, and_comm]

section Geometric
variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ}
    (fs : Fin r → Poly K n) (ds : Fin r → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
local notation "I" => equationsIdeal K fs ds hom
local notation "G" => Katz.quotientPieces (I)
local notation "Z" => AlgebraicGeometry.Proj (G)
local notation "coord" => fun i : Fin n ↦ Ideal.Quotient.mk (I).toIdeal (X i)
local notation "U" => fun i : Fin n ↦ Proj.basicOpen (G) ((coord) i)

private theorem coordinateOpen_closedPoint (x : closedPoints (Z)) (j : Fin n) :
    x.val ∈ (U) j ↔ (fibreClosedEquiv fs ds hom x).val.rep j ≠ 0 := by
  let p := (fibreClosedEquiv fs ds hom x).val
  change X j ∉ (fibreInclusion fs ds hom x.val).asHomogeneousIdeal ↔ p.rep j ≠ 0
  rw [←fibreClosedEquiv_coordinates fs ds hom x]
  change X j ∉ (vectorPrime p.rep p.rep_ne_zero).asHomogeneousIdeal ↔ p.rep j ≠ 0
  rw [mem_vectorPrime_iff _ (isHomogeneous_X K j),eval_X]

private theorem coordinateOpen_of_slice (j : Fin n) (point : (coordinateSlice fs j).Nonempty) :
    ((U) j : Set (Z)).Nonempty := by
  obtain ⟨v, sol, vj⟩ := point
  have nz : v ≠ 0 := fun h ↦ one_ne_zero (vj.symm.trans (congrFun h j))
  let p : projectiveLocus fs := ⟨mk K v nz, (projectiveLocus_mk_iff hom nz).2 sol⟩
  let x := (fibreClosedEquiv fs ds hom).symm p
  refine ⟨x.val, (coordinateOpen_closedPoint fs ds hom x j).2 ?_⟩
  rw [show fibreClosedEquiv fs ds hom x = p from Equiv.apply_symm_apply ..]
  obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep K v nz
  change (mk K v nz).rep j ≠ 0
  rw [←hu, Pi.smul_apply, Units.smul_def, vj, smul_eq_mul, mul_one]
  exact u.ne_zero

private theorem chartOverlap [IsIntegral (Z)] (j l : Fin n)
    (uj : ((U) j : Set (Z)).Nonempty) (ul : ((U) l : Set (Z)).Nonempty) :
    ∃ x ∈ coordinateSlice fs l, x j ≠ 0 := by
  have : JacobsonSpace (Z) := LocallyOfFiniteType.jacobsonSpace (projectiveProjection K fs ds hom)
  have meet := nonempty_preirreducible_inter ((U) j).isOpen ((U) l).isOpen uj ul
  obtain ⟨z, ⟨zj,zl⟩, closed⟩ := nonempty_inter_closedPoints meet (((U) j).isOpen.inter ((U) l).isOpen).isLocallyClosed
  let x : closedPoints (Z) := ⟨z,closed⟩
  let p := fibreClosedEquiv fs ds hom x
  have hj : p.val.rep j ≠ 0 := (coordinateOpen_closedPoint fs ds hom x j).1 zj
  have hl : p.val.rep l ≠ 0 := (coordinateOpen_closedPoint fs ds hom x l).1 zl
  refine ⟨(p.val.rep l)⁻¹ • p.val.rep, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · rw [(hom i).eval_smul, p.property i, mul_zero]
  · exact inv_mul_cancel₀ hl
  · exact mul_ne_zero (inv_ne_zero hl) hj

private theorem chartGeometry [IsIntegral (Z)] (j : Fin n) (openPoint : ((U) j : Set (Z)).Nonempty)
    (degree : ∀ i, 0 < ds i) (small : dimAtMost (singularCI fs) 0) :
    (vanishingIdeal K (coordinateSlice fs j)).IsPrime ∧ affineDim (coordinateSlice fs j) = ↑(n-r-1) := by
  let J := Ideal.span (Set.range (Fin.snoc fs (X j-1)))
  let B := Poly K n ⧸ J
  let a := coordDegree fs ds hom j
  let e := Proj.basicOpenIsoSpec (G) ((coord) j) a one_pos
  have : Nonempty ((U) j) := openPoint.to_subtype
  have : Nonempty (Spec (.of (Away (G) ((coord) j)))) := Nonempty.map e.hom inferInstance
  have : IsIntegral (Spec (.of (Away (G) ((coord) j)))) :=
    isIntegral_of_isOpenImmersion (Proj.awayι (G) ((coord) j) a one_pos)
  have : IsDomain (Away (G) ((coord) j)) := (affine_isIntegral_iff _).1 this
  have : IsDomain B := (normalizedChartEquiv fs ds hom j).symm.toMulEquiv.isDomain _
  have prime : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime J).mp this
  have eq : coordinateSlice fs j = zeroLocus K J := by
    rw [coordinateSlice_locus, show J = _ from rfl, zeroLocus_span]
    ext x
    simp [locus, aeval_eq_eval, Fin.forall_iff_succAbove (Fin.last r)]
  have ideal : vanishingIdeal K (coordinateSlice fs j) = J := by
    rw [eq, vanishingIdeal_zeroLocus_eq_radical, prime.isRadical.radical]
  refine ⟨ideal.symm ▸ prime, ?_⟩
  change ringKrullDim (Poly K n ⧸ vanishingIdeal K (coordinateSlice fs j)) = _
  rw [ideal]
  let p := Spec.map (CommRingCat.ofHom (algebraMap K B))
  have : SmoothOfRelativeDimension (n-r-1) p := by
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (n-r-1))).2
    rw [show n-r-1 = n-(r+1) by omega]
    apply quotient_relativeDimension_of_independentRows (Ω := K)
    simpa [MvPolynomial.map_id] using normalizedSlice_independentRows (ds := fun i ↦ ds i-1)
      (fun i ↦ by simpa only [Nat.sub_add_cancel (degree i)] using hom i) small j
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim B).symm.trans (fourierSmoothIntegral_dimension p _)

include hom in
/-- A dense coordinate chart of the actual smooth quotient curve, in any
characteristic. In every other chart its omitted geometric points are finite. -/
theorem smoothProjectiveCurve_denseChart (degree : ∀ i, 0 < ds i) (curve : n-r = 2)
    (dim : affineDim (locus fs) = ↑(n-r)) (small : dimAtMost (singularCI fs) 0) :
    ∃ j : Fin n, (vanishingIdeal K (coordinateSlice fs j)).IsPrime ∧ affineDim (coordinateSlice fs j) = 1 ∧
      ∀ l : Fin n, {x | x ∈ coordinateSlice fs l ∧ x j = 0}.Finite := by
  have : IsIntegral (Z) := smoothCompleteIntersection_integral fs ds degree hom (by omega) dim small
  obtain ⟨z⟩ := (inferInstance : Nonempty (Z))
  have inside : z ∈ ⨆ i, (U) i := (chartCover fs ds hom).symm ▸ (show z ∈ (⊤ : (Z).Opens) from trivial)
  obtain ⟨j, zj⟩ := TopologicalSpace.Opens.mem_iSup.mp inside
  have uj : ((U) j : Set (Z)).Nonempty := ⟨z,zj⟩
  have ⟨prime,mainDim⟩ := chartGeometry fs ds hom j uj degree small
  have one : n-r-1 = 1 := by omega
  refine ⟨j, prime, by simpa [one] using mainDim, fun l ↦ ?_⟩
  by_contra infinite
  let S := coordinateSlice fs l
  let E := {x | x ∈ S ∧ x j = 0}
  have inf : E.Infinite := infinite
  have incl : E ⊆ S := fun _ h ↦ h.1
  have ul := coordinateOpen_of_slice fs ds hom l (inf.nonempty.mono incl)
  obtain ⟨p, d⟩ := chartGeometry fs ds hom l ul degree small
  have dense := infiniteSubset_dense_in_curve S E p (by simpa [one] using d.le) incl inf
  have van : X j ∈ vanishingIdeal K E := fun x hx ↦ by simpa only [aeval_X] using hx.2
  rw [dense] at van
  obtain ⟨x,hx,nz⟩ := chartOverlap fs ds hom j l uj ul
  exact nz (by simpa using van x hx)

end Geometric
end DimensionGrowth.Marmon
