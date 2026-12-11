/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeProductDegree
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.CurveLinearSections
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! The conjugate-intersection cost in the strong coefficient-height cutoff. An integral curve that splits
geometrically has at most the square of its degree many rational projective
points. The same bound applies on every affine chart. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Scalar extension of coordinate vectors preserves distinct projective
points. The proportionality factor descends by evaluating at a nonzero
coordinate of the second vector. -/
private theorem extendProjectivePoints {K E : Type*} [Field K] [Field E] {n : ℕ}
    (ι : K →+* E) :
    ∃ f : Point K n → Point E n, Function.Injective f ∧ ∀ p,
      ∃ a : E, (f p).rep = a • extendVec ι p.rep := by
  let v (p : Point K n) := extendVec ι p.rep
  have nv (p) : v p ≠ 0 := fun h ↦ p.rep_ne_zero
    (funext fun i ↦ ι.injective ((congrFun h i).trans ι.map_zero.symm))
  let f (p) := Projectivization.mk E (v p) (nv p)
  refine ⟨f,?_,fun p ↦ ?_⟩
  · intro p r eq
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' E _ _ _ _).mp eq
    obtain ⟨i,hi⟩ : ∃ i, r.rep i ≠ 0 := Function.ne_iff.mp r.rep_ne_zero
    have coeff (j) : c*ι (r.rep j)=ι (p.rep j) := congrFun hc j
    have desc : ι (p.rep i/r.rep i)=c := by
      rw [map_div₀,div_eq_iff ((map_ne_zero ι).mpr hi)]
      exact (coeff i).symm
    rw [←p.mk_rep,←r.mk_rep]
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
    refine ⟨p.rep i/r.rep i,funext fun j ↦ ι.injective ?_⟩
    change ι ((p.rep i/r.rep i)*r.rep j)=ι (p.rep j)
    rw [map_mul,desc,coeff]
  · obtain ⟨a,scale⟩ := Projectivization.exists_smul_eq_mk_rep E (v p) (nv p)
    exact ⟨a,scale.symm⟩

/-- Two distinct geometric components of an integral curve contain
every rational point. Projective Bézout bounds their zero-dimensional
intersection over any characteristic-zero base field. -/
theorem nongeometricCurve_projectiveCount {K : Type} [Field K] [CharZero K] {n δ : ℕ}
    (I : Ideal (Poly K n)) (hi : IsProjectiveIdeal I) (deg : DimDegree I 1 δ)
    (splits : ¬primeGeometric I) :
    (idealPoints I).Finite ∧ (idealPoints I).ncard ≤ δ^2 := by
  let : I.IsPrime := hi.2.1
  let E := Alg K
  let ι := algebraMap K E
  obtain ⟨P,hP,Q,hQ,ne⟩ := distinct_geometric_minimalPrimes I splits
  obtain ⟨hp,p,bp,pp,dp⟩ := geometricComponent_degree I hi deg P hP
  obtain ⟨hq,q,bq,pq,dq⟩ := geometricComponent_degree I hi deg Q hQ
  obtain ⟨pieces,budget,props,cover⟩ := projectiveIntersection_degreeCover hp hq dp dq pp pq
  have inc : ¬ Q ≤ P := fun le ↦ ne ((hP.2 hQ.1 le).antisymm le)
  obtain ⟨g,hg,ng⟩ := Set.not_subset.mp inc
  let : P.IsPrime := hp.2.1
  have dim (t) (ht : t ∈ pieces) : DimDegree t.1 0 t.2.2 := by
    obtain ⟨above,prime,_,degree⟩ := props t ht
    have le : P ≤ t.1 := le_sup_left.trans above
    have nz : Ideal.Quotient.mk P g ≠ 0 := fun eq ↦ ng (Ideal.Quotient.eq_zero_iff_mem.mp eq)
    have cut := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor le) (Ideal.Quotient.factor_surjective le)
      (mem_nonZeroDivisors_of_ne_zero nz)
      (show Ideal.Quotient.factor le (Ideal.Quotient.mk P g) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (above (Ideal.mem_sup_right hg)))
    rw [coneDimension_of_dimDegree _ prime degree,coneDimension_of_dimDegree _ hp dp] at cut
    have small : t.2.1+1+1 ≤ 1+1 := by exact_mod_cast cut
    exact (show t.2.1 = 0 by omega) ▸ degree
  obtain ⟨f,injective,scale⟩ := extendProjectivePoints (n:=n) ι
  have point (p : Point K n) (hp : p ∈ idealPoints I) :
      ∃ t ∈ pieces, f p ∈ idealPoints t.1 := by
    let v := extendVec ι p.rep
    have nv : v ≠ 0 := fun eq ↦ p.rep_ne_zero
      (funext fun i ↦ ι.injective ((congrFun eq i).trans ι.map_zero.symm))
    have on : v ∈ zeroLocus E (P ⊔ Q) := by
      intro u hu
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hu
      rw [map_add,rationalPoint_mem_geometricComponent I P hP hp _ ha,
        rationalPoint_mem_geometricComponent I Q hQ hp _ hb,add_zero]
    obtain ⟨t,ht,member⟩ := (cover _ nv).mp on
    obtain ⟨a,scale'⟩ := scale p
    refine ⟨t,ht,?_⟩
    change (f p).rep ∈ zeroLocus E t.1
    rw [scale']
    exact homogeneous_zeroLocus_smul t.1 (props t ht).2.1.1 member a
  have bounded (T : Finset (Point K n)) (sub : ↑T ⊆ idealPoints I) : T.card ≤ δ^2 := by
    let V := T.image f
    let part (t : Ideal (Poly E n) × ℕ × ℕ) := V.filter (· ∈ idealPoints t.1)
    have sum := cardinal_le_cover_sum V pieces part (fun t ↦ t.2.2) (by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨t,ht,mem⟩ := point x (sub hx)
      exact ⟨t,ht,Finset.mem_filter.mpr ⟨hp,mem⟩⟩) (by
      intro t ht
      obtain ⟨finite,size⟩ := zeroDimensional_pointCount t.1 (dim t ht)
      exact (Set.ncard_coe_finset (part t)).symm.trans_le
        ((Set.ncard_le_ncard (fun p hp ↦ (Finset.mem_filter.mp hp).2) finite).trans size))
    rw [← Finset.card_image_of_injective T injective]
    exact sum.trans (budget.trans (by simpa [pow_two] using Nat.mul_le_mul bp bq))
  have finite : (idealPoints I).Finite := by
    by_contra infinite
    obtain ⟨T,sub,card⟩ := Set.Infinite.exists_subset_card_eq infinite (δ^2+1)
    have := bounded T sub
    omega
  exact ⟨finite,(Set.ncard_eq_toFinset_card _ finite).trans_le (bounded _ (by simp))⟩

theorem nongeometricCurve_chartCount {K : Type} [Field K] [CharZero K] {n δ : ℕ}
    (I : Ideal (Poly K (n+1))) (hi : IsProjectiveIdeal I) (deg : DimDegree I 1 δ)
    (splits : ¬primeGeometric I) :
    CardBound {x : Vec K n | Fin.snoc x 1 ∈ zeroLocus K I} ((δ:ℝ)^2) := by
  let v (x : Vec K n) := Fin.snoc (α:=fun _ ↦ K) x 1
  have last (x : Vec K n) : v x (Fin.last n)=1 := Fin.snoc_last ..
  have nv (x) : v x ≠ 0 := fun h ↦ one_ne_zero ((last x).symm.trans (congrFun h (Fin.last n)))
  let f (x) := Projectivization.mk K (v x) (nv x)
  have inj : Function.Injective f := by
    intro x y he
    obtain ⟨a,scale⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp he
    have one : a=1 := by simpa only [Pi.smul_apply,smul_eq_mul,last,mul_one] using congrFun scale (Fin.last n)
    rw [one,one_smul] at scale
    exact funext fun i ↦ by simpa only [v,Fin.snoc_castSucc] using (congrFun scale i.castSucc).symm
  have maps : Set.MapsTo f {x : Vec K n | v x ∈ zeroLocus K I} (idealPoints I) := by
    intro x hx
    obtain ⟨a,scale⟩ := Projectivization.exists_smul_eq_mk_rep K (v x) (nv x)
    change (f x).rep ∈ zeroLocus K I
    rw [←scale]
    exact homogeneous_zeroLocus_smul I hi.1 hx a.val
  obtain ⟨finite,bound⟩ := nongeometricCurve_projectiveCount I hi deg splits
  refine ⟨finite.of_injOn maps inj.injOn,?_⟩
  exact_mod_cast (Set.ncard_le_ncard_of_injOn f maps inj.injOn finite).trans bound

end DimensionGrowth
