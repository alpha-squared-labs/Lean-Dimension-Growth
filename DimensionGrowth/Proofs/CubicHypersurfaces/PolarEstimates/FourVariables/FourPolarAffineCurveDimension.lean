/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveCertificate
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGaussMinimalImage
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import all DimensionGrowth.Proofs.Algebra.Polynomials.HomogeneousProportionalityDimension
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarJacobianGraphs

/-! A proper ternary quadratic-cubic intersection at infinity forces every
affine offset to be a genuine curve, including reducible or singular offsets. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- Homogenize in a fourth coordinate. The cone has dimension at most two
by its cut at infinity, and at least two by the two equations through zero.
Its nonzero affine chart is a curve. -/
theorem fourPolar_affineCurve_dimension {k : Type} [Field k] (q f : Poly k 3)
    (dq : q.totalDegree=2) (df : f.totalDegree=3)
    (boundary : affineDim {x | eval x (atInfinity q)=0 ∧ eval x (atInfinity f)=0}=1) :
    affineDim {x | eval x (geometric q)=0 ∧ eval x (geometric f)=0}=1 := by
  let K := Alg k
  let a := geometric q
  let g := geometric f
  let A := homogenized a 2
  let G := homogenized g 3
  let E : Set (Poly K (3+1)) := {A,G}
  let Z := zeroLocus K (Ideal.span E)
  let S := {x : Vec K 3 | eval x a=0 ∧ eval x g=0}
  let T := {x | eval x (atInfinity q)=0 ∧ eval x (atInfinity f)=0}
  have adeg : a.totalDegree=2 := (show a.totalDegree=q.totalDegree by simp [a,geometric,totalDegree,
    support_map_of_injective _ (algebraMap k (Alg k)).injective]).trans dq
  have gdeg : g.totalDegree=3 := (show g.totalDegree=f.totalDegree by simp [g,geometric,totalDegree,
    support_map_of_injective _ (algebraMap k (Alg k)).injective]).trans df
  have ah := homogenized_homogeneous a 2
  have gh := homogenized_homogeneous g 3
  have mem (x : Vec K 4) : x∈Z ↔ eval x A=0 ∧ eval x G=0 := by
    simp [Z,E,zeroLocus_span,aeval_eq_eval]
  have atZero (x : Vec K 3) : Fin.cons 0 x∈Z ↔ x∈T := by
    rw [mem,homogenized_atZero,homogenized_atZero]
    change (_=0 ∧ _=0) ↔ eval x (atInfinity q)=0 ∧ eval x (atInfinity f)=0
    simp only [atInfinity,dq,df,geometric,a,g,boundary_map_homogeneousComponent]
  have atOne (x : Vec K 3) : Fin.cons 1 x∈Z ↔ x∈S := by
    rw [mem,homogenized_atOne a adeg.le,homogenized_atOne g gdeg.le]
    rfl
  have small : dimAtMost T 1 := dimAtMost_of_affineDim_le T boundary.le
  have cone : dimAtMost Z (1+1:ℕ) := by
    refine homogeneousCone_dimension_of_firstCut E ?_ T small ?_
    · intro p hp
      rcases (show p=A ∨ p=G from hp) with rfl|rfl
      · exact ⟨2,ah⟩
      · exact ⟨3,gh⟩
    · intro z hz zero
      apply (atZero (Fin.tail z)).mp
      rwa [←zero,Fin.cons_self_tail]
  have stable (t : K) (_ : t≠0) (x : Vec K 4) (hx : x∈Z) : t • x∈Z := by
    obtain ⟨left,right⟩ := (mem x).mp hx
    exact (mem _).mpr ⟨by rw [ah.eval_smul,left,mul_zero],by rw [gh.eval_smul,right,mul_zero]⟩
  have chart := scalarStable_nonzeroLevel_dimension cone stable (X (0 : Fin 4)) (1:K) (by simp)
  have supS : dimAtMost S 1 := by
    apply dimAtMost_subset _ (coordinateImage_dimAtMost chart Fin.succ)
    intro x hx
    exact ⟨Fin.cons 1 x,⟨(atOne x).mpr hx,by simp⟩,funext fun i ↦ Fin.cons_succ ..⟩
  have coneLower := equations_lower [A,G] (by
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨by rw [eval_zero]; exact ah.coeff_eq_zero (by simp),
      by rw [eval_zero];exact gh.coeff_eq_zero (by simp)⟩)
  have both : {x | ∀ p∈[A,G],eval x p=0}=Z := by ext z;rw [mem];simp
  rw [both] at coneLower
  have nonempty : S.Nonempty := by
    by_contra no
    have all (x : Vec K 4) (hx : x∈Z) : x 0=0 := by
      by_contra nz
      let t := (x 0)⁻¹
      have head : (t • x) 0=1 := inv_mul_cancel₀ nz
      apply no
      exact ⟨Fin.tail (t • x),(atOne _).mp (by rw [←head,Fin.cons_self_tail];exact stable t (inv_ne_zero nz) x hx)⟩
    let L : Vec K 4 →ₗ[K] Vec K 3 := LinearMap.funLeft _ _ Fin.succ
    let J : Vec K 3 →ₗ[K] Vec K 4 := LinearMap.pi (Fin.cons 0 fun i ↦ LinearMap.proj i)
    have bound := linearImage_dimension_le T Z L J (fun x hx ↦ (atZero (Fin.tail x)).mp (by
      rw [←all x hx,Fin.cons_self_tail];exact hx)) (fun x hx ↦ by
        funext j
        cases j using Fin.cases with
        | zero => exact (all x hx).symm
        | succ i => exact rfl)
    have impossible := coneLower.trans (add_le_add_left (bound.trans boundary.le) _)
    norm_num at impossible
  obtain ⟨x,hx⟩ := nonempty
  let M := vanishingIdeal K ({x} : Set (Vec K 3))
  obtain ⟨P,prime,_,cuts,lower⟩ := successiveCuts_dimension M [a,g] (by
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨(mem_vanishingIdeal_singleton_iff _ _).mpr hx.1,(mem_vanishingIdeal_singleton_iff _ _).mpr hx.2⟩)
    ⊥ Ideal.isPrime_bot bot_le
  have le : zeroLocus K P⊆S := fun y hy ↦ ⟨hy a (cuts a (by simp)),hy g (cuts g (by simp))⟩
  have eq : affineDim (zeroLocus K P)=ringKrullDim (Poly K 3 ⧸ P) := by
    rw [affineDim,IsPrime.vanishingIdeal_zeroLocus]
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin,←eq] at lower
  have bound := lower.trans (add_le_add_left (affineDim_mono le) _)
  rcases supS with empty|⟨d,actual,cap⟩
  · exact ((Set.not_nonempty_iff_eq_empty.mpr empty) ⟨x,hx⟩).elim
  rw [actual] at bound
  change (3 : WithBot ℕ∞)≤(d : WithBot ℕ∞)+2 at bound
  have pos : 3≤d+2 := by exact_mod_cast bound
  exact actual.trans (by exact_mod_cast (show d=1 by omega))

end DimensionGrowth
