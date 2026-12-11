/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneCoordinateProjection
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicReduction
public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.ProjectedIntegralEquation
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceResidueClasses
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.SmoothTopReduction
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicLines
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.SpaceCurveBoxCount
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffinePolynomialTests
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! A transverse coordinate graph of the saturated plane, with the same
pivot in the number field and the residue field. A geometric line in its
affine special fibre lifts to a geometric line through the original residue. -/

@[expose] public noncomputable section
open MvPolynomial NumberField
namespace DimensionGrowth

/-- A plane containing an actual integral point has an affine pivot which is
a unit at the specified prime, after one scalar normalization. -/
theorem primitiveAffinePlane {K k : Type} [Field K] [NumberField K] [Field k]
    (red : 𝓞 K →+* k) (sur : Function.Surjective red) (I : Ideal (Poly K 4))
    (v : Vec K 4) (nv : v ≠ 0) (plane : linForm v ∈ I) (a : Vec (𝓞 K) 3)
    (on : Fin.snoc (algebraMap (𝓞 K) K ∘ a) 1 ∈ zeroLocus K I) :
    ∃ (w : Vec (𝓞 K) 4) (j : Fin 3), red (w j.castSucc) ≠ 0 ∧ linForm (algebraMap (𝓞 K) K ∘ w) ∈ I := by
  let φ := algebraMap (𝓞 K) K
  let p := RingHom.ker red
  let : p.IsMaximal := RingHom.ker_isMaximal_of_surjective red sur
  obtain ⟨w,c,_,scale,i,unit⟩ := primePrimitiveTuple v nv p (NeZero.ne p)
  have coef : φ ∘ w = c • v := funext scale
  have eq : linForm (φ ∘ w) = C c * linForm v := by
    rw [coef]; simp [linForm,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  have mem : linForm (φ ∘ w) ∈ I := eq ▸ I.mul_mem_left _ plane
  suffices ∃ j : Fin 3, red (w j.castSucc) ≠ 0 by
    obtain ⟨j,hj⟩ := this; exact ⟨w,j,hj,mem⟩
  by_contra! zero
  have constant : (∑ j : Fin 3, w j.castSucc * a j) + w (Fin.last 3) = 0 := RingOfIntegers.coe_injective (by
    have h := on _ mem
    change eval (Fin.snoc (φ ∘ a) 1) (linForm (φ ∘ w)) = 0 at h
    rw [linForm,map_sum,Fin.sum_univ_castSucc] at h
    simpa only [φ,map_add,map_sum,map_mul,map_zero,eval_C,eval_X,Fin.snoc_last,Fin.snoc_castSucc,
      Function.comp_apply,mul_one] using h)
  have last : red (w (Fin.last 3)) = 0 := by
    simpa only [map_add,map_sum,map_mul,zero,zero_mul,Finset.sum_const_zero,zero_add,map_zero] using congrArg red constant
  exact unit (show red (w i) = 0 by induction i using Fin.lastCases <;> first | exact last | apply zero)

def planeGraphSection {R : Type} [CommRing R] (w : Vec R 4) (j : Fin 3) (F : Poly R 4) : Poly R 2 :=
  aeval (planeGraphLift (C ∘ w) j (Fin.cons 1 X)) F

theorem planeGraphSection_eval {R E : Type} [CommRing R] [Field E] (φ : R →+* E)
    (w : Vec R 4) (j : Fin 3) (F : Poly R 4) (z : Vec E 2) :
    eval z (map φ (planeGraphSection w j F)) =
      eval (planeGraphLift (φ ∘ w) j (Fin.cons 1 z)) (map φ F) := by
  let ev := (eval z).comp (map (σ := Fin 2) φ)
  have values : ev ∘ planeGraphLift (C ∘ w) j (Fin.cons 1 X) =
      planeGraphLift (φ ∘ w) j (Fin.cons 1 z) := by
    rw [planeGraphLift_map]
    congr 1
    · funext i; simp [ev]
    · funext i; cases i using Fin.cases <;> simp [ev]
  induction F using MvPolynomial.induction_on with
  | C a => simp [planeGraphSection]
  | add f g hf hg => simpa only [planeGraphSection,map_add] using congrArg₂ (· + ·) hf hg
  | mul_X f i hf =>
    simp only [planeGraphSection,map_mul,aeval_X,map_X,eval_X] at hf ⊢
    exact congrArg₂ (· * ·) hf (congrFun values i)

private theorem graph_smul_add {k : Type} [Field k] (w : Vec k 4) (j : Fin 3) (t : k) (x y : Vec k 3) :
    planeGraphLift w j (t • x+y) = t • planeGraphLift w j x + planeGraphLift w j y := by
  funext i
  induction i using Fin.lastCases with
  | last => simp only [planeGraphLift,Fin.snoc_last,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  | cast i =>
    induction i using j.succAboveCases with
    | p i => simp only [planeGraphLift,Fin.snoc_castSucc,Fin.insertNth_apply_succAbove,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    | x =>
      simp only [planeGraphLift,Fin.snoc_castSucc,Fin.insertNth_apply_same,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,mul_add,Finset.sum_add_distrib]
      rw [show (∑ h, w (planeProjectionIndex j h) * (t*x h)) =
        t*∑ h, w (planeProjectionIndex j h)*x h by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      ring

theorem planeProjection_affineChart {R : Type} [One R] (z : Vec R 3) (j : Fin 3) :
    Fin.snoc z 1 ∘ planeProjectionIndex j = Fin.cons 1 (j.removeNth z) := by
  funext h; cases h using Fin.cases <;>
    simp only [Function.comp_apply,planeProjectionIndex,Fin.cons_zero,Fin.cons_succ,Fin.snoc_last,Fin.snoc_castSucc,Fin.removeNth]

/-- Restricting to this plane cannot introduce a line through r in an
ordinary class, as the pivot is a unit and both other coordinates survive. -/
theorem ordinaryPlaneGraph_noLine {k : Type} [Field k] (f : Poly k 3) (df : f.totalDegree = 3)
    (w : Vec k 4) (j : Fin 3) (pivot : w j.castSucc ≠ 0) (r : Vec k 3)
    (on : ∑ i, w i * (Fin.snoc r 1 : Vec k 4) i = 0) (ordinary : ordinaryCubicResidue f r) :
    ∀ v : Vec (Alg k) 2, v ≠ 0 → ∃ t : Alg k,
      eval (t • v+algebraMap k (Alg k) ∘ j.removeNth r)
        (geometric (planeGraphSection w j (integralCubicClosure f))) ≠ 0 := by
  intro v nv
  let ι := algebraMap k (Alg k)
  let b := ι ∘ w
  let p := b j.castSucc
  let R := ι ∘ r
  have np : p ≠ 0 := (map_ne_zero ι).mpr pivot
  have plane : ∑ i, b i*(Fin.snoc R 1 : Vec (Alg k) 4) i = 0 := by
    have cast : ι ∘ Fin.snoc r 1 = Fin.snoc R 1 := by
      funext i; induction i using Fin.lastCases <;> simp only [Function.comp_apply,Fin.snoc_last,Fin.snoc_castSucc,map_one,R]
    rw [← cast]
    simpa only [b,Function.comp_apply,map_sum,map_mul,map_zero] using congrArg ι on
  let Z := Fin.cons (α := fun _ : Fin 3 ↦ Alg k) 0 v
  let d := planeGraphLift b j Z
  let u := p⁻¹ • Fin.init d
  have nu : u ≠ 0 := by
    intro h; apply nv
    funext i
    have atI := congrFun h (j.succAbove i)
    simpa only [u,d,Z,Fin.init,Pi.smul_apply,smul_eq_mul,planeGraphLift,Fin.snoc_castSucc,
      Fin.insertNth_apply_succAbove,Fin.cons_succ,Pi.zero_apply,← mul_assoc,show b j.castSucc = p from rfl,
      inv_mul_cancel₀ np,one_mul] using atI
  obtain ⟨t,test⟩ := ordinary u nu
  refine ⟨t,?_⟩
  let z := j.removeNth R
  have zz : Fin.cons (α := fun _ : Fin 3 ↦ Alg k) 1 (t • v + z) = t • Z + Fin.cons 1 z := by
    funext h; cases h using Fin.cases <;> simp [Z]
  have base : planeGraphLift b j (Fin.cons 1 z) = p • Fin.snoc R 1 := by
    simpa only [planeProjection_affineChart] using planeGraphLift_recover b (Fin.snoc R 1) j plane
  have lift : planeGraphLift b j (Fin.cons 1 (t • v+z)) = p • Fin.snoc (t • u+R) 1 := by
    rw [zz,graph_smul_add,base]
    funext i
    induction i using Fin.lastCases with
    | last => simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,planeGraphLift,Fin.snoc_last,Z,Fin.cons_zero,mul_zero,zero_add]
    | cast i =>
      simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Fin.snoc_castSucc]
      change t*d i.castSucc+p*R i = p*(t*(p⁻¹*d i.castSucc)+R i)
      field_simp
  have degree : (map ι f).totalDegree = 3 := by
    simpa only [totalDegree,support_map_of_injective f ι.injective] using df
  change eval (t • v+z) (map ι _) ≠ 0
  rw [planeGraphSection_eval,integralCubicClosure_map,integralCubicClosure_field,lift,
    (affineCubicClosure_homogeneous _ _ _).eval_smul,affineCubicClosure_chartValue _ degree]
  change eval (t • u+R) (map ι f) ≠ 0 at test
  simpa only [one_smul,add_zero] using mul_ne_zero (pow_ne_zero 3 np) test

/-- A scalar multiple of the original coordinate-plane equation is
chosen primitive at P. All original points have the same two retained
coordinates in the generic equation and in its smooth residue class. -/
theorem ordinaryPlaneConic_model {K k : Type} [Field K] [NumberField K] [Field k]
    (red : 𝓞 K →+* k) (sur : Function.Surjective red) (f : Poly (𝓞 K) 3)
    (r : Vec k 3) (df : (map red f).totalDegree = 3) (ordinary : ordinaryCubicResidue (map red f) r)
    (I : Ideal (Poly K 4)) (pr : IsProjectiveIdeal I) (geom : primeGeometric I) (curve : DimDegree I 1 2)
    (inside : affineCubicClosure (map (algebraMap (𝓞 K) K) f) 1 0 ∈ I)
    (w : Vec (𝓞 K) 4) (j : Fin 3) (unit : red (w j.castSucc) ≠ 0)
    (plane : linForm (algebraMap (𝓞 K) K ∘ w) ∈ I)
    (a : Vec (𝓞 K) 3) (ra : red ∘ a = r) (on : Fin.snoc (algebraMap (𝓞 K) K ∘ a) 1 ∈ zeroLocus K I) :
    ∃ q : Poly (𝓞 K) 2, q.totalDegree = 2 ∧ Irreducible (geometric (map (algebraMap (𝓞 K) K) q)) ∧
      (∃ l, eval (j.removeNth r) (pderiv l (map red q)) ≠ 0) ∧
      ∀ x : Vec (𝓞 K) 3, Fin.snoc (algebraMap (𝓞 K) K ∘ x) 1 ∈ zeroLocus K I → eval (j.removeNth x) q = 0 := by
  let φ := algebraMap (𝓞 K) K
  let ι := algebraMap K (Alg K)
  let p := RingHom.ker red
  let : p.IsMaximal := RingHom.ker_isMaximal_of_surjective red sur
  let A := planeCoordinateMatrix j
  have up : φ (w j.castSucc) ≠ 0 := (map_ne_zero_iff φ RingOfIntegers.coe_injective).mpr (fun z ↦ unit (by rw [z,map_zero]))
  obtain ⟨G,ker,form,proj⟩ := planeCoordinateProjection_equation I pr geom curve (φ ∘ w) j up plane
  let g := firstChart (1:K) G
  have dg : g.totalDegree = 2 := firstChart_degree_of_irreducible form.1 form.irreducible (by decide)
  have ir : Irreducible (geometric g) := by
    change Irreducible (map ι (firstChart 1 G))
    rw [firstChart_map,map_one]
    exact firstChart_irreducible (form.1.map _) form.2 (by decide) (firstChart_degree_of_irreducible (form.1.map _) form.2 (by decide))
  obtain ⟨q,c,nc,model,m,prim⟩ := primePrimitiveMvPolynomial g (irreducible_of_geometric ir).ne_zero p (NeZero.ne p)
  have nz : map red q ≠ 0 := fun h ↦ prim (by rw [RingHom.mem_ker,← coeff_map,h]; rfl)
  have dq : q.totalDegree = 2 := by
    have d : (map φ q).totalDegree = 2 := by
      rw [model,totalDegree_mul_of_isDomain (C_ne_zero.mpr nc) (irreducible_of_geometric ir).ne_zero,totalDegree_C,zero_add,dg]
    simpa only [φ,totalDegree,support_map_of_injective q RingOfIntegers.coe_injective] using d
  have iq : Irreducible (geometric (map φ q)) := by
    have id : geometric (map φ q) = C (ι c)*geometric g := by simp [model,geometric,φ,ι]
    exact id ▸ (irreducible_isUnit_mul (((map_ne_zero _).mpr nc).isUnit.map C)).mpr ir
  have relation : G ∈ RingHom.ker (projectionMap I A) := ker ▸ Ideal.mem_span_singleton_self _
  have points (x : Vec (𝓞 K) 3) (hx : Fin.snoc (φ ∘ x) 1 ∈ zeroLocus K I) : eval (j.removeNth x) q = 0 := by
    have img := projectionKernel_eval I A relation (Fin.snoc (φ ∘ x) 1) hx
    rw [planeCoordinateMatrix_eval,planeProjection_affineChart] at img
    apply RingOfIntegers.coe_injective
    rw [map_eval,model,map_mul,eval_C,show eval (φ ∘ j.removeNth x) g = 0 from (firstChart_eval ..).trans img,mul_zero,map_zero]
  let F := integralCubicClosure f
  let H := planeGraphSection w j F
  have div : g ∣ map φ H := by
    apply geometricPolynomial_divides _ _ ir
    intro z hz
    have hit : Fin.cons 1 z ∈ intMap A '' zeroLocus (Alg K) I := by
      rw [proj.2.1]
      change eval (Fin.cons 1 z) (geometric G) = 0
      change eval z (map ι (firstChart 1 G)) = 0 at hz
      rwa [firstChart_map,map_one,firstChart_eval] at hz
    obtain ⟨x,hx,eq⟩ := hit
    have pl : ∑ i, ((ι.comp φ) ∘ w) i*x i = 0 := by simpa [linForm,aeval_def] using hx _ plane
    change eval z (map ι (map φ (planeGraphSection w j F))) = 0
    rw [map_map,planeGraphSection_eval,← eq,planeCoordinateMatrix_eval,planeGraphLift_recover _ _ _ pl]
    have hf : map (ι.comp φ) F = geometric (affineCubicClosure (map φ f) 1 0) := by
      rw [← map_map,show F = integralCubicClosure f from rfl,integralCubicClosure_map,integralCubicClosure_field]; rfl
    rw [hf]
    have cut : eval x (geometric (affineCubicClosure (map φ f) 1 0)) = 0 := by
      simpa only [geometric,eval_map,aeval_def] using hx _ inside
    have hom : (geometric (affineCubicClosure (map φ f) 1 0)).IsHomogeneous 3 :=
      (affineCubicClosure_homogeneous _ _ _).map ι
    rw [hom.eval_smul,cut,mul_zero]
  have divRed := primePrimitiveFactor_reduces red sur q H nz (model ▸
    ((associated_unit_mul_left g _ (nc.isUnit.map C)).dvd_iff_dvd_left.mpr div))
  have plInt : ∑ i, w i * (Fin.snoc a 1 : Vec (𝓞 K) 4) i = 0 := RingOfIntegers.coe_injective (by
    have e := on _ plane
    change eval (Fin.snoc (φ ∘ a) 1) (linForm (φ ∘ w)) = 0 at e
    have cast : φ ∘ Fin.snoc a 1 = Fin.snoc (φ ∘ a) 1 := by
      funext i; induction i using Fin.lastCases <;> simp only [Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last,map_one]
    rw [← cast] at e
    simpa only [φ,linForm,map_sum,map_mul,eval_C,eval_X,Function.comp_apply,map_zero] using e)
  have plRed : ∑ i, (red ∘ w) i * (Fin.snoc r 1 : Vec k 4) i = 0 := by
    have cast : red ∘ Fin.snoc a 1 = Fin.snoc r 1 := by
      rw [← ra]; funext i; induction i using Fin.lastCases <;> simp only [Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last,map_one]
    rw [← cast]
    simpa only [Function.comp_apply,map_sum,map_mul,map_zero] using congrArg red plInt
  have smooth := ordinaryPlaneConic_smooth (map red H) (map red q) (j.removeNth r) divRed
    ((Finset.sup_mono (support_map_subset red q)).trans dq.le)
    (by rw [← ra]; exact (map_eval red (j.removeNth a) q).symm.trans (by rw [points a on,map_zero])) (by
      have h := ordinaryPlaneGraph_noLine (map red f) df (red ∘ w) j unit r plRed ordinary
      intro v nv; obtain ⟨t,ht⟩ := h v nv; refine ⟨t,?_⟩
      rw [geometric,map_map,planeGraphSection_eval]
      rw [geometric,planeGraphSection_eval] at ht
      simpa only [F,integralCubicClosure_map,map_map,RingHom.coe_comp,Function.comp_assoc] using ht)
  exact ⟨q,dq,iq,smooth,points⟩

end DimensionGrowth
