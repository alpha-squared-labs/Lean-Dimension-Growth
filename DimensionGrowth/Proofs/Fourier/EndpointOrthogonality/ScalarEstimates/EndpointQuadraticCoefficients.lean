/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointContainingBlock
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicSlices
import Mathlib.Algebra.MvPolynomial.Funext

/-! Recovery of the quadratic coefficients in the original residue
field and of a quadratic model on any slice with zero cubic at
infinity. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {m : ℕ}

/-- An actual quadratic polynomial in odd characteristic has a
symmetric matrix presentation. This also covers constant and affine
polynomials. -/
theorem endpointPolynomial_quadraticModel (P : Poly k m) (degree : P.totalDegree ≤ 2) (odd : (2:k) ≠ 0) :
    ∃ (A : Mat k m) (D : Vec k m) (g : k), A.IsSymm ∧ ∀ w, eval w P = quad A w + dot D w + g := by
  let Q := homogeneousComponent 2 P
  obtain ⟨M,symm,_,evalQ⟩ := quadric_gradient (Q := Q) (homogeneousComponent_mem 2 P)
  obtain ⟨D,repr⟩ := homogeneous_one (homogeneousComponent_mem 1 P)
  let A := (2:k)⁻¹ • M
  have eqQ (w) : quad A w = eval w Q := by
    change w ⬝ᵥ (((2:k)⁻¹ • M) *ᵥ w) = _
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul,show w ⬝ᵥ (M *ᵥ w) = _ from evalQ w,inv_mul_cancel_left₀ odd]
  have all : ∑ i ∈ Finset.range 3, homogeneousComponent i P = P := by
    rw [←Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ degree)),sum_homogeneousComponent]
    intro i _ high
    exact homogeneousComponent_eq_zero _ _ (by simpa using high)
  have decomposed : C (P.coeff 0) + linForm D + Q = P := by
    simpa only [Q,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,homogeneousComponent_zero,repr] using all
  refine ⟨A,D,P.coeff 0,symm.smul _,fun w ↦ ?_⟩
  have value := congrArg (eval w) decomposed
  simp only [map_add,eval_C] at value
  rw [←value,eqQ,show eval w (linForm D) = dot D w from by simp [linForm,dot]]
  ring

/-- The values on original points determine and descend every
symmetric coefficient. The second finite differences on pairs of unit
vectors work on the diagonal as well, even over the field of order 3. -/
theorem endpointQuadratic_coefficientsDescend {K : Type} [Field K] (ι : k →+* K) (two : (2:k) ≠ 0)
    (F : Vec k m → k) (A : Mat K m) (D : Vec K m) (g : K) (symm : A.IsSymm)
    (over : ∀ w, ι (F w) = quad A (extendVec ι w)+dot D (extendVec ι w)+g) :
    ∃ (B : Mat k m) (v : Vec k m) (r : k), B.IsSymm ∧ B.map ι = A ∧ extendVec ι v = D ∧ ι r = g := by
  let axis (i : Fin m) : Vec k m := Pi.single i 1
  let geo (i : Fin m) : Vec K m := Pi.single i 1
  let B (i j : Fin m) := (F (axis i + axis j)-F (axis i)-F (axis j)+F 0)/2
  let v (i : Fin m) := F (axis i)-F 0-B i i
  have nz : (2:K) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero ι).mpr two
  have ez : extendVec ι (0:Vec k m) = 0 := by ext; simp [extendVec]
  have eaxis (i) : extendVec ι (axis i) = geo i := by
    funext j; simp [axis,geo,extendVec,Pi.single_apply,apply_ite]
  have add (i j) : extendVec ι (axis i+axis j) = geo i+geo j :=
    (show extendVec ι (axis i+axis j) = extendVec ι (axis i)+extendVec ι (axis j) by ext; simp [extendVec]).trans
      (congrArg₂ (·+·) (eaxis i) (eaxis j))
  have constant : ι (F 0) = g := by
    simpa only [ez,quad,Matrix.mulVec_zero,dot,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero,zero_add] using over 0
  let val (w : Vec K m) := quad A w + dot D w + g
  have polar (x y : Vec K m) : val (x+y) - val x - val y + g = 2*(x ⬝ᵥ (A *ᵥ y)) := by
    change ((x+y) ⬝ᵥ (A *ᵥ (x+y)) + D ⬝ᵥ (x+y) + g) - (x ⬝ᵥ (A *ᵥ x)+D ⬝ᵥ x+g)
      - (y ⬝ᵥ (A *ᵥ y)+D ⬝ᵥ y+g) + g = _
    rw [Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_add,
      symm.dotProduct_mulVec_comm (x := y) (y := x)]
    ring
  have entry (i j) : geo i ⬝ᵥ (A *ᵥ geo j) = A i j := by
    rw [show geo i = Pi.single i 1 from rfl,single_one_dotProduct]
    exact dotProduct_single_one _ _
  have bm (i j) : ι (B i j) = A i j := by
    change ι ((_ - _ - _ + _) / 2) = _
    rw [map_div₀,map_ofNat,map_add,map_sub,map_sub,over,over,over,constant,add,eaxis,eaxis]
    change (val (geo i+geo j) - val (geo i) - val (geo j)+g)/2 = _
    rw [polar,entry,mul_div_cancel_left₀ _ nz]
  refine ⟨Matrix.of B,v,F 0,?_,Matrix.ext fun i j ↦ bm i j,?_,constant⟩
  · apply Matrix.ext
    intro i j
    apply ι.injective
    exact (bm j i).trans ((congrFun (congrFun symm i) j).trans (bm i j).symm)
  · funext i
    change ι (F (axis i)-F 0-B i i) = D i
    rw [map_sub,map_sub,bm,constant,over,eaxis,show quad A (geo i) = _ from entry i i,
      show dot D (geo i) = D i from dotProduct_single_one ..]
    ring

end DimensionGrowth
