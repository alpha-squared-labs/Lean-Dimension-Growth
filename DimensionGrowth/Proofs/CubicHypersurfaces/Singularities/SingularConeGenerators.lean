/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularLineSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplanes
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A cone over a singular integral plane cubic has a geometric singular
generator. In the ruled affine cubic estimate this puts every cone with singular boundary in
the already counted singular-line alternative. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

omit [CharZero k] in
/-- The first derivatives inherit every translation direction of F. -/
theorem vertex_pderiv (F : Poly k n) {v : Vec k n} (hv : v ∈ vertex F) (i : Fin n) :
    v ∈ vertex (pderiv i F) := by
  change (∑ l, v l • pderiv l (pderiv i F)) = 0
  have eq := congrArg (pderiv i) (show (∑ l, v l • pderiv l F) = 0 from hv)
  rw [map_sum,map_zero] at eq
  refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans eq
  simp only [smul_eq_C_mul,pderiv_C_mul,pderiv_comm l i]

omit [CharZero k] in
private theorem rank_of_pair {u v : Vec k n} (ind : LinearIndependent k ![u,v]) :
    finrank k (Submodule.span k ({u,v} : Set _)) = 2 := by
  have pair : Set.range ![u,v] = ({u,v} : Set _) := by ext; simp [or_comm]
  rw [← pair,finrank_span_eq_card ind,Fintype.card_fin]

/-- A nonzero vertex of an integral ternary cubic would span a line on
the cubic with a smooth point of a transverse section. That line would
give a linear factor over the geometric field. -/
theorem ternaryCubic_noVertex [IsAlgClosed k] {G : Poly k 3} (hom : G.IsHomogeneous 3)
    (irr : Irreducible G) {v : Vec k 3} (hv : v ∈ vertex G) : v = 0 := by
  by_contra nv
  obtain ⟨a,j,_,transverse,⟨S,size,roots⟩,_⟩ := cubicPencil_threePoles G hom irr
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let w (i) := ((a i).val:k)
  let L := cubicPencilMap w (j.val:k)
  let p := L ![z,1]
  let P := polar G (cubicPencilCentre w)
  have on : eval p G = 0 := (eval_linearPullback L _ G).symm.trans ((roots z).mp hz)
  have smooth : eval p P ≠ 0 := transverse ![z,1] (fun eq ↦ one_ne_zero (congrFun eq 1)) on
  have singular := (pointOrder_two_iff_singular G v).mp
    (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) ((cubicTriplePoint_iff_vertex hom v).mpr hv))
  have pv : eval v P = 0 := by simp [P,polar,smul_eq_C_mul,singular.2]
  have ind : LinearIndependent k ![p,v] := linearIndependent_fin2.mpr ⟨nv,fun c eq ↦ smooth (by
    change c • v = p at eq
    rw [← eq,(cubicPolar_homogeneous hom _).eval_smul,pv,mul_zero])⟩
  obtain ⟨M,one,prime,dvd,_⟩ := hyperplaneFactor (Submodule.span k ({p,v} : Set _)) (rank_of_pair ind) G (by
    intro x hx
    obtain ⟨s,t,rfl⟩ := Submodule.mem_span_pair.mp hx
    rw [eval_add_vertex G hv,hom.eval_smul,on,mul_zero])
  have le := totalDegree_le_of_dvd_of_isDomain (prime.irreducible.associated_of_dvd irr dvd).symm.dvd prime.ne_zero
  rw [one,hom.totalDegree irr.ne_zero] at le
  omega

/-- The vertex cannot lie in the plane at infinity, even if its cubic
section is singular. -/
theorem cubicCone_vertexAtInfinity [IsAlgClosed k] {F : Poly k 4} (hom : F.IsHomogeneous 3)
    (irr : Irreducible (linearPullback (cubicInfinity k) F)) {v : Vec k 4} (hv : v ∈ vertex F)
    (zero : v 0 = 0) : v = 0 := by
  let J := cubicInfinity k
  have split : J (Fin.tail v) = v := by change Fin.cons 0 (Fin.tail v) = v; rw [← zero,Fin.cons_self_tail]
  have restricted : Fin.tail v ∈ vertex (linearPullback J F) := by
    change polar (linearPullback J F) _ = 0
    rw [polar_linearPullback,split,show polar F v = 0 from hv,map_zero]
  have tail := ternaryCubic_noVertex (homogeneous_linearPullback J hom) irr restricted
  rw [← split,tail,map_zero]

omit [CharZero k] in
/-- A singularity of the boundary lifts to an ambient singularity on a
cone with affine vertex. The last three gradient coordinates vanish by
restriction, and the vertex derivative forces the first one to vanish. -/
theorem cubicCone_boundarySingularity {F : Poly k 4} {v : Vec k 4} (hv : v ∈ vertex F) (affine : v 0 ≠ 0)
    {p : Vec k 3} (sing : p ∈ singularCone (linearPullback (cubicInfinity k) F)) :
    cubicInfinity k p ∈ singularCone F := by
  let y := cubicInfinity k p
  obtain ⟨on,orth⟩ := (singular_linearPullback_iff ..).mp sing
  have spatial (i : Fin 3) : eval y (pderiv i.succ F) = 0 := by
    have h := orth (cubicInfinity k (Pi.single i 1)) ⟨_,rfl⟩
    change (∑ l, Fin.cons (α := fun _ : Fin 4 ↦ k) 0 (Pi.single i 1) l * eval y (pderiv l F)) = 0 at h
    rw [Fin.sum_univ_succ] at h
    simpa [Pi.single_apply,ite_mul] using h
  refine ⟨on,fun i ↦ ?_⟩
  cases i using Fin.cases with
  | succ i => exact spatial i
  | zero =>
    apply (mul_eq_zero.mp (show v 0 * eval y (pderiv 0 F) = 0 from ?_)).resolve_left affine
    have h := congrArg (eval y) (show polar F v = 0 from hv)
    simp only [polar,smul_eq_C_mul,map_sum,map_mul,eval_C,map_zero] at h
    rw [Fin.sum_univ_succ] at h
    simpa only [spatial,mul_zero,Finset.sum_const_zero,add_zero] using h

/-- The whole generator is singular, including the vertex and its point
at infinity. All calculations take place over the algebraic closure. -/
theorem cubicCone_singularGenerator [IsAlgClosed k] (F : Poly k 4) (hom : F.IsHomogeneous 3)
    (irr : Irreducible (linearPullback (cubicInfinity k) F)) (rank : effective F < 4)
    (p : Vec k 3) (np : p ≠ 0) (sing : p ∈ singularCone (linearPullback (cubicInfinity k) F)) :
    ∃ U : Submodule k (Vec k 4), finrank k U = 2 ∧ (U : Set _) ⊆ singularCone F := by
  let V := LinearMap.ker (Fintype.linearCombination k (fun i ↦ pderiv i F))
  have sum : effective F + finrank k V = 4 := (vertex_kernel_rank F).2
  obtain ⟨v,nv⟩ := (finrank_pos_iff_exists_ne_zero (R := k) (M := V)).mp (by omega)
  have nonzero : v.val ≠ 0 := fun e ↦ nv (Subtype.ext e)
  have affine : v.val 0 ≠ 0 := fun zero ↦ nonzero (cubicCone_vertexAtInfinity hom irr v.property zero)
  let y := cubicInfinity k p
  have sg := cubicCone_boundarySingularity v.property affine sing
  have ind : LinearIndependent k ![y,v.val] := linearIndependent_fin2.mpr ⟨nonzero,fun c eq ↦ by
    change c • v.val = y at eq
    have z : c = 0 := (mul_eq_zero.mp (show c * v.val 0 = 0 from congrFun eq 0)).resolve_right affine
    rw [z,zero_smul] at eq
    exact np (funext fun i ↦ (congrFun eq i.succ).symm)⟩
  refine ⟨_,rank_of_pair ind,?_⟩
  rintro x hx
  obtain ⟨s,t,rfl⟩ := Submodule.mem_span_pair.mp hx
  refine ⟨?_,fun i ↦ ?_⟩
  · rw [eval_add_vertex F v.property,hom.eval_smul,sg.1,mul_zero]
  · rw [eval_add_vertex _ (vertex_pderiv F v.property i),(show (pderiv i F).IsHomogeneous 2 from hom.pderiv).eval_smul,sg.2 i,mul_zero]

/-- The singular-line alternative in the original homogenization of the ruled-slice and cubic
threefold counts also includes every cone whose integral cubic at infinity is singular. -/
theorem affineCone_singularBoundary {f : Poly k 3} (deg : f.totalDegree = 3)
    (top : geoForm 3 (homogeneousComponent 3 f)) (rank : effective (homogenized f 3) < 4)
    (bad : ¬ smoothTop f) :
    ∃ U : Submodule (Alg k) (Vec (Alg k) 4), finrank (Alg k) U = 2 ∧
      (U : Set _) ⊆ singularCone (geometric (homogenized f 3)) := by
  let ι := algebraMap k (Alg k)
  let F := geometric (homogenized f 3)
  have boundary : linearPullback (cubicInfinity (Alg k)) F = geometric (homogeneousComponent 3 f) := by
    change linearPullback _ (MvPolynomial.map ι (homogenized f 3)) = MvPolynomial.map ι (homogeneousComponent 3 f)
    rw [homogenized_map,homogenized_cubicBoundary,boundary_map_homogeneousComponent]
  obtain ⟨p,hp,np⟩ := Set.not_subset.mp bad
  have atInf : p ∈ singularCone (geometric (homogeneousComponent 3 f)) := by
    simpa only [atInfinity,deg] using hp
  have eff : effective F < 4 := by change effective (MvPolynomial.map ι _) < 4; rwa [effective_baseChange]
  exact cubicCone_singularGenerator F ((homogenized_homogeneous ..).map ι) (boundary ▸ top.2) eff p np (boundary ▸ atInf)

end DimensionGrowth
