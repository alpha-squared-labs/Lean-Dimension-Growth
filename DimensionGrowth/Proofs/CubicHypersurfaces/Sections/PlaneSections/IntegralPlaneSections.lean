/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TransverseCubicAxis
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernarySectionOpen
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicLines
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceSectionCriteria
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularConeGenerators
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedTernary
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-! A bounded integral plane with irreducible cubic equation. Through a
simple intersection of the chosen axis there is only one tangent line
in a plane containing the axis. A third column avoids that line being
contained in the cubic at all three intersection points at once. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private def differentialAt (F : Poly k n) (p : Vec k n) : Module.Dual k (Vec k n) :=
  Fintype.linearCombination k fun i ↦ eval p (pderiv i F)

private theorem differentialAt_apply (F : Poly k n) (p x : Vec k n) :
    differentialAt F p x = eval p (polar F x) := by
  simp [differentialAt,Fintype.linearCombination_apply,polar,smul_eq_C_mul]

private def tangentProjection (l : Module.Dual k (Vec k n)) (u : Vec k n) :
    Vec k n →ₗ[k] Vec k n := l u • LinearMap.id - l.smulRight u

/-- The nonvanishing test excludes a cubic line in the tangent hyperplane
at a simple intersection with the axis. Its degree in the third column
is at most three. -/
private theorem tangentCubic_nonzero [IsAlgClosed k] {F : Poly k (n+1)}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (l : Module.Dual k (Vec k (n+1)))
    (u : Vec k (n+1)) (regular : l u ≠ 0) : linearPullback (tangentProjection l u) F ≠ 0 := by
  have nl : l ≠ 0 := fun z ↦ regular (z ▸ rfl)
  have rank := Module.Dual.finrank_ker_add_one_of_ne_zero nl
  rw [finrank_fin_fun] at rank
  obtain ⟨v,hv,out⟩ := irreducibleCubic_properHyperplane F hom irr l.ker (Nat.succ.inj rank)
  have image : tangentProjection l u v = (l u) • v := by
    change (l u) • v - (l v) • u = _
    rw [LinearMap.mem_ker.mp hv,zero_smul,sub_zero]
  intro vanish
  have value := congrArg (eval v) vanish
  rw [eval_linearPullback,image,hom.eval_smul,map_zero] at value
  exact (mul_ne_zero (pow_ne_zero _ regular) out) value

private theorem ternaryColumns_apply (u v w : Vec k n) (x : Vec k 3) :
    ternaryFrameMap ![u,v,w] x = x 0 • u + x 1 • v + x 2 • w := by
  funext i
  simp [ternaryFrameMap,mulVec,dotProduct,Fin.sum_univ_three,mul_comm]

private theorem planeCubic_of_tangentTests [Infinite k] (F : Poly k n)
    (hom : F.IsHomogeneous 3) (u v w : Vec k n) (outside : eval u F ≠ 0)
    (avoid : ∀ t : k, eval (t • u+v) F = 0 →
      eval (tangentProjection (differentialAt F (t • u+v)) u w) F ≠ 0) :
    Irreducible (restricted F ![u,v,w]) := by
  let J := ternaryFrameMap ![u,v,w]
  let H := linearPullback J F
  rw [restricted_eq_linearPullback]
  change Irreducible H
  have centre : J ![1,0,0] = u := by simp [J,ternaryColumns_apply]
  have out : eval ![1,0,0] H ≠ 0 := by rwa [show H = _ from rfl,eval_linearPullback,centre]
  have nh : H ≠ 0 := fun z ↦ out (z ▸ map_zero _)
  by_contra red
  obtain ⟨L,Q,linear,_,_,factor⟩ := linearQuadricProduct (homogeneous_linearPullback J hom) nh red
  obtain ⟨a,rfl⟩ := homogeneous_one linear
  change H = linForm a * Q at factor
  have leading : a 0 ≠ 0 := by
    intro z
    exact out (by simp [factor,linForm,Fin.sum_univ_three,z])
  let t := -(a 1)/(a 0)
  let b := -(a 2)/(a 0)
  let p : Vec k 3 := ![t,1,0]
  let q : Vec k 3 := ![b,0,1]
  let W := LinearMap.ker (dotProductEquiv k (Fin 3) a)
  have wp : p ∈ W := by
    change a ⬝ᵥ p = 0
    simp [dotProduct,Fin.sum_univ_three,p,t]
    field_simp
    ring
  have wq : q ∈ W := by
    change a ⬝ᵥ q = 0
    simp [dotProduct,Fin.sum_univ_three,q,b]
    field_simp
    ring
  have van (z) (hz : z ∈ W) : eval z H = 0 := by
    have lz : eval z (linForm a) = 0 := by
      change (∑ i, a i * z i) = 0 at hz
      simpa [linForm] using hz
    rw [factor,map_mul,lz,zero_mul]
  have jp : J p = t • u+v := by simp [J,p,ternaryColumns_apply]
  have jq : J q = b • u+w := by simp [J,q,ternaryColumns_apply]
  have hp := van p wp
  have hq := van q wq
  change eval p (linearPullback J F) = 0 at hp
  change eval q (linearPullback J F) = 0 at hq
  rw [eval_linearPullback,jp] at hp
  rw [eval_linearPullback,jq] at hq
  have tang := polar_vanishes_on_subspace van wq p wp
  let l := differentialAt F (t • u+v)
  have coeff : b * l u + l w = 0 := by
    change eval p (polar (linearPullback J F) q) = 0 at tang
    rw [polar_linearPullback,eval_linearPullback,jp,jq,← differentialAt_apply,map_add,map_smul] at tang
    exact tang
  have im : tangentProjection l u w = l u • (b • u+w) := by
    change l u • w - l w • u = _
    rw [show l w = -(l u*b) by linear_combination coeff]
    simp [smul_add,smul_smul,sub_eq_add_neg,add_comm]
  apply avoid t hp
  change eval (tangentProjection l u w) F = 0
  rw [im,hom.eval_smul,hq,mul_zero]

/-- An already prescribed transverse line extends to an integral plane
section by choosing its third column in the grid 0 through 9. -/
theorem integralPlane_on_transverseAxis [IsAlgClosed k] [CharZero k] {F : Poly k (n+1)}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (u v : Vec k (n+1)) (out : eval u F ≠ 0)
    (S : Finset k) (size : S.card = 3) (roots : ∀ t, t ∈ S ↔ eval (t • u+v) F = 0)
    (transverse : ∀ t ∈ S, eval (t • u+v) (polar F u) ≠ 0) :
    ∃ c : Fin (n+1) → Fin 10, Irreducible (restricted F ![u,v,fun i ↦ ((c i).val:k)]) := by
  classical
  let l (t : k) := differentialAt F (t • u+v)
  let G (t : k) := linearPullback (tangentProjection (l t) u) F
  have nz (t) (ht : t ∈ S) : G t ≠ 0 := tangentCubic_nonzero hom irr (l t) u (by
    rw [show l t = _ from rfl,differentialAt_apply]; exact transverse t ht)
  have degree (t) : (G t).totalDegree ≤ 3 := (homogeneous_linearPullback _ hom).totalDegree_le
  let P := ∏ t ∈ S, G t
  have np : P ≠ 0 := Finset.prod_ne_zero_iff.mpr nz
  have dp : P.totalDegree ≤ 9 := (totalDegree_finsetProd ..).trans
    ((Finset.sum_le_sum fun t _ ↦ degree t).trans (by simp [size]))
  obtain ⟨c,hc⟩ := boundedPolynomialValue P np dp
  let w (i) := ((c i).val:k)
  refine ⟨c,planeCubic_of_tangentTests F hom u v w out ?_⟩
  intro t h hit
  apply hc
  change eval w (∏ h ∈ S, G h) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero ((roots t).mpr h) ((eval_linearPullback ..).trans hit)

/-- The first column ranges over entries 0 through 3, the second over
a fixed grid depending on n, and the third over 0 through 9. -/
theorem boundedIntegral_planeCubic (n : ℕ) (hn : 3 ≤ n) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k n),
      F.IsHomogeneous 3 → Irreducible F →
      ∃ (a : Fin n → Fin 4) (b : Fin n → Fin (D+1)) (c : Fin n → Fin 10),
        Irreducible (restricted F ![fun i ↦ ((a i).val:k),fun i ↦ ((b i).val:k),fun i ↦ ((c i).val:k)]) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  obtain ⟨D,axis⟩ := boundedCubic_transverseAxis (m+1) (by omega)
  refine ⟨D,?_⟩
  intro k _ _ _ F hom irr
  obtain ⟨a,b,out,S,size,roots,transverse⟩ := axis k F hom irr
  obtain ⟨c,good⟩ := integralPlane_on_transverseAxis hom irr _ _ out S size roots transverse
  exact ⟨a,b,c,good⟩

/-- One list of integral frames works over all characteristic-zero fields
in a fixed ambient dimension. The chosen ternary equation stays
irreducible over the algebraic closure of the original field. -/
theorem finiteIntegralTernarySections (n : ℕ) (hn : 3 ≤ n) :
    ∃ frames : Finset (Fin 3 → Vec ℤ n), ∀ (K : Type) [Field K] [CharZero K] (F : Poly K n),
      geoForm 3 F → ∃ A ∈ frames, let cols (i j) := (A i j : K)
        Function.Injective (ternaryFrameMap cols) ∧ geoForm 3 (restricted F cols) := by
  classical
  obtain ⟨D,choosePlane⟩ := boundedIntegral_planeCubic n hn
  let frame (s : (Fin n → Fin 4) × (Fin n → Fin (D+1)) × (Fin n → Fin 10)) : Fin 3 → Vec ℤ n :=
    ![fun i ↦ (s.1 i).val,fun i ↦ (s.2.1 i).val,fun i ↦ (s.2.2 i).val]
  refine ⟨Finset.univ.image frame,?_⟩
  intro K _ _ F geo
  let ι := algebraMap K (Alg K)
  obtain ⟨a,b,c,plane⟩ := choosePlane (Alg K) (geometric F) (geo.1.map ι) geo.2
  let A := frame (a,b,c)
  let cols (i j) := (A i j:K)
  let extCols (i) := ι ∘ cols i
  have eq : extCols = ![fun i ↦ ((a i).val : Alg K),fun i ↦ ((b i).val : Alg K),fun i ↦ ((c i).val : Alg K)] := by
    funext i j
    fin_cases i <;> simp [extCols,cols,A,frame,Function.comp_def,ι]
  have geom : Irreducible (restricted (geometric F) extCols) := eq ▸ plane
  let L := ternaryFrameMap extCols
  have irr : Irreducible (linearPullback L (geometric F)) := by
    rw [← restricted_eq_linearPullback (geometric F) extCols]
    exact geom
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    apply ternaryCubic_noVertex (homogeneous_linearPullback L (geo.1.map ι)) irr
    change polar (linearPullback L (geometric F)) x = 0
    rw [polar_linearPullback,hx]
    simp [polar]
  have ind : LinearIndependent (Alg K) extCols := Matrix.mulVec_injective_iff.mp inj
  have original : LinearIndependent K cols := (linearIndependent_algebraMap_comp_iff (S := Alg K) (v := cols)).mp ind
  refine ⟨A,Finset.mem_image.mpr ⟨(a,b,c),Finset.mem_univ _,rfl⟩,Matrix.mulVec_injective_iff.mpr original,?_,?_⟩
  · rw [restricted_eq_linearPullback]; exact homogeneous_linearPullback _ geo.1
  · change Irreducible (MvPolynomial.map ι (restricted F cols))
    rw [restricted_map]
    exact geom

end DimensionGrowth
