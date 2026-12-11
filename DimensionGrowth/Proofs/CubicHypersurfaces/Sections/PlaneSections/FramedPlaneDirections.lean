/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.OrdinaryPlaneChart
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentFrameCurves

/-! A plane through the chosen centre in tangent coordinates. A unit
pivot lets us project actual points by deleting one coordinate, with no
loss in the other two relative widths. -/

@[expose] public noncomputable section
open Matrix MvPolynomial NumberField
namespace DimensionGrowth

/-- The columns represent the inverse direction chart multiplied by wⱼ. -/
def planeDirectionMatrix {R : Type} [CommRing R] (w : Vec R 3) (j : Fin 3) :
    Matrix (Fin 3) (Fin 2) R := of fun i h ↦
  (j.insertNth (-w (j.succAbove h)) (Pi.single h (w j)) : Vec R 3) i

private theorem directionRow {R : Type} [CommRing R] (w : Vec R 3) (j : Fin 3) (v : Vec R 2) (h : Fin 2) :
    (planeDirectionMatrix w j *ᵥ v) (j.succAbove h) = w j*v h := by
  simp [planeDirectionMatrix,mulVec,dotProduct,Pi.single_apply,ite_mul]

theorem planeDirectionMatrix_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (w : Vec R 3) (j : Fin 3) :
    (planeDirectionMatrix w j).map φ = planeDirectionMatrix (φ ∘ w) j := by
  ext i h
  induction i using j.succAboveCases with
  | x => simp [planeDirectionMatrix]
  | p v => by_cases e : v = h <;> simp [planeDirectionMatrix,e]

theorem planeDirectionMatrix_injective {k : Type} [Field k] (w : Vec k 3) (j : Fin 3) (pivot : w j ≠ 0) :
    Function.Injective (planeDirectionMatrix w j).mulVec := fun v z eq ↦ funext fun h ↦
  mul_left_cancel₀ pivot (by simpa only [directionRow] using congrFun eq (j.succAbove h))

theorem planeDirectionMatrix_recover {k : Type} [Field k] (w : Vec k 3) (j : Fin 3) (z : Vec k 3)
    (on : w ⬝ᵥ z = 0) : planeDirectionMatrix w j *ᵥ j.removeNth z = w j • z := by
  change ∑ i, w i*z i = 0 at on
  rw [Fin.sum_univ_succAbove _ j] at on
  funext i
  induction i using j.succAboveCases with
  | p h => exact directionRow ..
  | x =>
    simp only [planeDirectionMatrix,mulVec,dotProduct,of_apply,Fin.insertNth_apply_same,neg_mul,
      Finset.sum_neg_distrib,Fin.removeNth,Pi.smul_apply,smul_eq_mul]
    exact (eq_neg_of_add_eq_zero_left on).symm

/-- Carry a plane relation through an arbitrary generic change of chart
before choosing its primitive integral normal in the short coordinates. -/
theorem linearChangeIdeal_plane {K : Type} [Field K] [Infinite K] {n : ℕ}
    (e : Vec K n ≃ₗ[K] Vec K n) (I : Ideal (Poly K n))
    (plane : ∃ v : Vec K n, v ≠ 0 ∧ linForm v ∈ I) :
    ∃ w : Vec K n, w ≠ 0 ∧ linForm w ∈ linearChangeIdeal e I := by
  obtain ⟨v,nv,mem⟩ := plane
  have hom : (linForm v).IsHomogeneous 1 := IsHomogeneous.sum _ _ 1 fun i _ ↦ isHomogeneous_C_mul_X (v i) i
  obtain ⟨w,eq⟩ := homogeneous_one (homogeneous_linearPullback e.toLinearMap hom)
  refine ⟨w,?_,eq ▸ (linearChangeIdeal_mem ..).mpr mem⟩
  intro zero
  apply nv
  funext i
  have test := eval_linearPullback e.toLinearMap (e.symm (Pi.single i 1)) (linForm v)
  rw [eq,zero,LinearEquiv.coe_toLinearMap,e.apply_symm_apply] at test
  rw [← dotProduct_single_one v i]
  simpa only [dotProduct,linForm,Pi.zero_apply,map_zero,zero_mul,Finset.sum_const_zero,map_sum,map_mul,eval_C,eval_X] using test.symm

/-- In the last-coordinate affine chart, provide the unit plane coordinate,
the equation of the generic image and recovery of every actual point from
the two short coordinates. -/
theorem centeredPlaneCubic_chart {K k : Type} [Field K] [NumberField K] [Field k]
    (red : 𝓞 K →+* k) (sur : Function.Surjective red)
    (I : Ideal (Poly K 4)) (pr : IsProjectiveIdeal I) (geom : primeGeometric I) (dim : DimDegree I 1 3)
    (plane : ∃ w : Vec K 4, w ≠ 0 ∧ linForm w ∈ I) (centre : Fin.snoc (0 : Vec K 3) 1 ∈ zeroLocus K I) :
    ∃ (w : Vec (𝓞 K) 3) (j : Fin 3) (q : Poly K 2), red (w j) ≠ 0 ∧ q.totalDegree = 3 ∧
      Irreducible (geometric q) ∧ let φ := algebraMap (𝓞 K) K
      ∀ z : Vec K 3, Fin.snoc z 1 ∈ zeroLocus K I →
        eval (j.removeNth z) q = 0 ∧ (planeDirectionMatrix w j).map φ *ᵥ j.removeNth z = φ (w j) • z := by
  let φ := algebraMap (𝓞 K) K
  obtain ⟨v,nv,mem⟩ := plane
  have z0 : φ ∘ (0 : Vec (𝓞 K) 3) = 0 := funext fun _ ↦ φ.map_zero
  obtain ⟨a,j,unit,rel⟩ := primitiveAffinePlane red sur I v nv mem 0 (z0 ▸ centre)
  let w := Fin.init a
  have uw : red (w j) ≠ 0 := unit
  have pivot : φ (w j) ≠ 0 := (map_ne_zero_iff φ RingOfIntegers.coe_injective).mpr (fun z ↦ uw (z ▸ red.map_zero))
  obtain ⟨G,kerG,form,_⟩ := planeCoordinateProjection_equation I pr geom dim (φ ∘ a) j pivot rel
  let q := firstChart (1:K) G
  let ι := algebraMap K (Alg K)
  have ir : Irreducible (geometric q) := by
    change Irreducible (map ι (firstChart 1 G))
    rw [firstChart_map,map_one]
    exact firstChart_irreducible (form.1.map _) form.2 (by decide)
      (firstChart_degree_of_irreducible (form.1.map _) form.2 (by decide))
  have affine (z : Vec K 3) (hz : Fin.snoc z 1 ∈ zeroLocus K I) : (φ ∘ w) ⬝ᵥ z + φ (a (Fin.last 3)) = 0 := by
    have eq := hz _ rel
    change eval (Fin.snoc z 1) (linForm (φ ∘ a)) = 0 at eq
    rw [linForm,map_sum,Fin.sum_univ_castSucc] at eq
    simpa only [dotProduct,w,Fin.init,map_mul,eval_C,eval_X,
      Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply,mul_one] using eq
  have const := affine 0 centre
  rw [dotProduct_zero,zero_add] at const
  refine ⟨w,j,q,unit,firstChart_degree_of_irreducible form.1 form.irreducible (by decide),ir,fun z hz ↦ ⟨?_,?_⟩⟩
  · have relation : G ∈ RingHom.ker (projectionMap I (planeCoordinateMatrix j)) :=
      kerG ▸ Ideal.mem_span_singleton_self _
    have e := projectionKernel_eval I _ relation (Fin.snoc z 1) hz
    rw [planeCoordinateMatrix_eval,planeProjection_affineChart] at e
    exact (firstChart_eval ..).trans e
  · rw [planeDirectionMatrix_map]
    exact planeDirectionMatrix_recover (φ ∘ w) j z (by simpa only [const,add_zero] using affine z hz)

end DimensionGrowth
