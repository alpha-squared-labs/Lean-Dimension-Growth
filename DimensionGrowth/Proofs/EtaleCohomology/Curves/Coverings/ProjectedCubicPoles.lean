/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SpaceCubicPlaneNode
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.OrdinaryProjectedRoots
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPlaneCubicCount
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.FieldDivision

/-! The rational singular point of a projected cubic lies in the affine
chart unless its infinity polynomial splits. A singularity at infinity
gives a rational double root, exhausting two of the three degrees. -/

public noncomputable section
open MvPolynomial NumberField
namespace DimensionGrowth

variable {K : Type} [Field K]

private theorem splitCubic_doubleRoot {p : Polynomial K} (deg : p.natDegree = 3)
    (x : K) (root : p.IsRoot x) (multiple : p.derivative.IsRoot x) : p.Splits := by
  have nz : p ≠ 0 := fun h ↦ by simp [h] at deg
  have order := (Polynomial.one_lt_rootMultiplicity_iff_isRoot nz).mpr ⟨root,multiple⟩
  obtain ⟨q,prod⟩ := (Polynomial.le_rootMultiplicity_iff nz).mp (show 2 ≤ p.rootMultiplicity x from order)
  have nl := Polynomial.X_sub_C_ne_zero x
  have nq : q ≠ 0 := right_ne_zero_of_mul (prod ▸ nz)
  have hd := deg
  rw [prod,Polynomial.natDegree_mul (pow_ne_zero _ nl) nq,Polynomial.natDegree_pow,
    Polynomial.natDegree_X_sub_C] at hd
  exact prod ▸ ((Polynomial.Splits.X_sub_C x).pow 2).mul (.of_natDegree_eq_one (by omega))

/-- A nonsplit degree-three boundary forces the rational node to be affine. -/
theorem projectedCubic_affineSingular {G : Poly K 3} (hom : G.IsHomogeneous 3)
    (point : ∃ y : Vec K 3, y ≠ 0 ∧ y ∈ singularCone G)
    (deg : (projectedInfinityPolynomial G).natDegree = 3)
    (nonsplit : ¬ (projectedInfinityPolynomial G).Splits) :
    (singularCone (geometric (firstChart 1 G))).Nonempty := by
  obtain ⟨y,ny,hy⟩ := point
  have scaled (t : K) : t • y ∈ singularCone G := by
    refine ⟨?_,fun i ↦ ?_⟩
    · rw [hom.eval_smul,hy.1,mul_zero]
    · rw [hom.pderiv.eval_smul,hy.2 i,mul_zero]
  by_cases affine : y 0 = 0
  · have last : y 2 ≠ 0 := by
      intro zero
      have mid : y 1 ≠ 0 := fun z ↦ ny (by ext i; fin_cases i <;> assumption)
      have shape : (y 1)⁻¹ • y = ![0,1,0] := by
        ext i; fin_cases i <;> simp [affine,zero,mid]
      exact (projectedInfinity_degree_iff (by decide) hom).mp deg (shape ▸ (scaled (y 1)⁻¹).1)
    let x := (y 2)⁻¹*y 1
    have shape : (y 2)⁻¹ • y = ![0,x,1] := by
      ext i; fin_cases i <;> simp [x,affine,last]
    have singular : ![0,x,1] ∈ singularCone G := shape ▸ scaled _
    have root (F : Poly K 3) (on : eval ![0,x,1] F = 0) : (projectedInfinityPolynomial F).IsRoot x := by
      simpa using (projectedInfinity_root (E := K) F x).mpr on
    have derived : (projectedInfinityPolynomial G).derivative = projectedInfinityPolynomial (pderiv 1 G) := by
      simp [projectedInfinityPolynomial,derivative_aeval,Fin.sum_univ_three]
    exact (nonsplit (splitCubic_doubleRoot deg x (root G singular.1) (derived ▸ root _ (singular.2 1)))).elim
  · let z := (y 0)⁻¹ • y
    have one : z 0 = 1 := inv_mul_cancel₀ affine
    let v := Fin.tail z
    have shape : Fin.cons 1 v = z := by rw [← one]; exact Fin.cons_self_tail z
    have node := firstChart_singular G 1 v (shape ▸ scaled _)
    let ι := algebraMap K (Alg K)
    let f := firstChart 1 G
    have value (g : Poly K 2) : eval (ι ∘ v) (geometric g) = ι (eval v g) := (map_eval ι v g).symm
    exact ⟨ι ∘ v,(value f).trans ((congrArg ι node.1).trans ι.map_zero),fun i ↦ by
      change eval (ι ∘ v) (pderiv i (map ι f)) = 0
      rw [pderiv_map]; exact (value _).trans ((congrArg ι (node.2 i)).trans ι.map_zero)⟩

/-- A nonsplit boundary has two distinct geometric directions in the
original binary top form, including for an irreducible cubic over K. -/
theorem projectedCubic_distinctPoles [NumberField K] (g : Poly (𝓞 K) 2)
    (deg : g.totalDegree = 3) (nonsplit : ¬ (planeBoundaryPolynomial g).Splits) :
    (hypersurface (geometric (homogeneousComponent 3 (map (algebraMap (𝓞 K) K) g)))).Nontrivial := by
  let p := planeBoundaryPolynomial g
  let E := Alg K
  let ι := algebraMap K E
  let H := homogeneousComponent 3 (map (algebraMap (𝓞 K) K) g)
  let P (x : E) := Projectivization.mk E ![x,1] (fun h ↦ one_ne_zero (congrFun h 1))
  have inj : Function.Injective P := by
    intro x y eq
    obtain ⟨a,scale⟩ := (Projectivization.mk_eq_mk_iff' E ..).mp eq
    have unit : a = 1 := by simpa using congrFun scale 1
    simpa [unit] using (congrFun scale 0).symm
  have hit {x : E} (hx : x ∈ p.rootSet E) : P x ∈ hypersurface (geometric H) := by
    have natural : (Polynomial.aeval x).comp (aeval (R := K) ![Polynomial.X,1]) = aeval (R := K) ![x,1] := by
      ext i; fin_cases i <;> simp
    have val := DFunLike.congr_fun natural H
    have aff : aeval ![Polynomial.X,1] H = p := by
      simp only [H,p,planeBoundaryPolynomial,deg,boundary_map_homogeneousComponent]
    rw [AlgHom.comp_apply,aff,(Polynomial.mem_rootSet.mp hx).2] at val
    have on : eval ![x,1] (geometric H) = 0 := by rw [geometric,eval_map]; exact val.symm
    obtain ⟨s,scale⟩ := Projectivization.exists_smul_eq_mk_rep E ![x,1] (fun h ↦ one_ne_zero (congrFun h 1))
    change eval (P x).rep (geometric H) = 0
    have hom : (geometric H).IsHomogeneous 3 := (homogeneousComponent_mem 3 _).map ι
    rw [← scale,Units.smul_def,hom.eval_smul,on,mul_zero]
  by_contra no
  have unique := Set.not_nontrivial_iff.mp no
  apply nonsplit
  apply (IsAlgClosed.splits (p.map ι)).of_splits_algebraMap
  intro x hx
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed ..).mpr
  intro σ
  apply inj
  apply unique (hit ?_) (hit hx)
  rw [Polynomial.mem_rootSet_of_ne (Polynomial.mem_rootSet.mp hx).1,Polynomial.aeval_algHom_apply,
    (Polynomial.mem_rootSet.mp hx).2,map_zero]

/-- For the very same primitive projected equation, a nonsplit cubic
boundary costs only a subpower of its projected box width. -/
theorem nonsplitSpaceCubic_planeCount (K : Type) [Field K] [NumberField K] (η : ℝ) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (I : Ideal (Poly K 4)), IsProjectiveIdeal I → DimDegree I 1 3 →
    (¬ ∃ v : Vec K 4, v ≠ 0 ∧ linForm v ∈ I) → (Fin 7 ↪ ↥(idealPoints I)) →
    ∀ (g : Poly (𝓞 K) 2), let f := map (algebraMap (𝓞 K) K) g
    let G := homogenized f 3
    g.totalDegree = 3 → Irreducible (geometric f) →
    (∃ u : ℤ × ℤ, RingHom.ker (projectionMap I (boundaryCentreMatrix u)) = Ideal.span {G} ∧
      projectionGeometry I (boundaryCentreMatrix u) G) →
    (planeBoundaryPolynomial g).natDegree = 3 → ¬ (planeBoundaryPolynomial g).Splits →
    ∀ W ≥ (2:ℝ), CardBound (zeroBox f W) (C*W^η) := by
  obtain ⟨C,hC,count⟩ := singularPlaneCubic_count K η hη
  refine ⟨C,hC,?_⟩
  intro I prime dim space points g f G deg irr model bd nonsplit W wide
  obtain ⟨u,kernel,image⟩ := model
  have df : f.totalDegree = 3 := by
    simpa only [f,totalDegree,support_map_of_injective _ RingOfIntegers.coe_injective] using deg
  have chart : firstChart 1 G = f := MvPolynomial.funext fun x ↦
    (firstChart_eval ..).trans (homogenized_atOne f df.le x)
  have ng : G ≠ 0 := fun h ↦ irr.ne_zero (by rw [← chart,h,map_zero,geometric,map_zero])
  have hom : G.IsHomogeneous 3 := homogenized_homogeneous ..
  have node := spaceCubic_plane_singular I prime dim space points u G kernel (hom.totalDegree ng) image
  have same : projectedInfinityPolynomial G = planeBoundaryPolynomial g := by
    simpa only [deg] using projectedInfinity_homogenized g
  have aff := projectedCubic_affineSingular hom node (same.symm ▸ bd) (same.symm ▸ nonsplit)
  exact count f W wide df irr (chart ▸ aff) (projectedCubic_distinctPoles g deg nonsplit)

end DimensionGrowth
