/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.ResidualSystems.SingleLineResidualNormBlock
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.AnisotropicBinaryConicBox
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
import all DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RationalFrame

/-! Integral points on each active binary-norm fibre, in the original
number-field box. A coordinate minor identifies the plane with two
original coordinates without enlarging either box side. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

/-- A two-dimensional rational direction on whose translates the
quadratic part is a fixed anisotropic form times one linear functional.
A rational cone quotient may add arbitrary original vertex coordinates. -/
structure RationalAnisotropicBinaryPlane {K : Type} [Field K] {n : ℕ} (F : Poly K n) where
  direction : Vec K 2 →ₗ[K] Vec K n
  injective : Function.Injective direction
  matrix : Mat K 2
  anisotropic : ∀ w, quad matrix w = 0 → w = 0
  coefficient : Dual K (Vec K n)
  active : coefficient ≠ 0
  linear : Vec K n → Dual K (Vec K 2)
  phase : ∀ y w, eval (y + direction w) F = eval y F + linear y w + coefficient y * quad matrix w

/-- Transport the plane to the original cubic through a rational linear
quotient and a section. The rank and the nonsplit quadratic form persist. -/
def RationalAnisotropicBinaryPlane.pullback {K : Type} [Field K] {m n : ℕ} {F : Poly K n} {G : Poly K m}
    (P : RationalAnisotropicBinaryPlane G) (π : Vec K n →ₗ[K] Vec K m) (s : Vec K m →ₗ[K] Vec K n)
    (right : Function.RightInverse s π) (present : ∀ x, eval x F = eval (π x) G) :
    RationalAnisotropicBinaryPlane F where
  direction := s.comp P.direction
  injective := right.injective.comp P.injective
  matrix := P.matrix
  anisotropic := P.anisotropic
  coefficient := P.coefficient.comp π
  active := fun zero ↦ P.active (LinearMap.ext fun x ↦ by
    simpa only [LinearMap.comp_apply,right x,LinearMap.zero_apply] using (LinearMap.congr_fun zero (s x)))
  linear := fun y ↦ P.linear (π y)
  phase := fun y w ↦ by
    rw [present,present,map_add,LinearMap.comp_apply,right,P.phase]; rfl

def EndpointBinaryNormBlock.numberFieldPlane {K : Type} [Field K] {n f t : ℕ}
    {E : Endpoint K n f t} (B : EndpointBinaryNormBlock E) : RationalAnisotropicBinaryPlane E.F where
  direction := frameEmbedding B.basis
  injective := frameEmbedding_injective _
  matrix := B.matrix
  anisotropic := B.anisotropic
  coefficient := dotProductEquiv K _ B.coefficient
  active := (dotProductEquiv K _).map_ne_zero_iff.mpr B.active
  linear := fun y ↦ (dotProductEquiv K _ (gradientAt E.F y)).comp (frameEmbedding B.basis)
  phase := fun y w ↦ by
    rw [B.phase]
    change _ + (frameEmbedding B.basis w) ⬝ᵥ gradientAt E.F y + (y ⬝ᵥ B.coefficient) * _ =
      _ + gradientAt E.F y ⬝ᵥ (frameEmbedding B.basis w) + (B.coefficient ⬝ᵥ y) * _
    rw [dotProduct_comm (frameEmbedding B.basis w),dotProduct_comm y]

private theorem binary_coordinate_projection {K : Type} [Field K] {n : ℕ}
    (L : Vec K 2 →ₗ[K] Vec K n) (inj : Function.Injective L) :
    ∃ (j : Fin 2 → Fin n) (e : Vec K 2 ≃ₗ[K] Vec K 2), ∀ w, e w = L w ∘ j := by
  let A := L.toMatrix'ᵀ
  have one : Function.Injective L.toMatrix'.mulVec :=
    fun x y h ↦ inj ((L.toMatrix'_mulVec x).symm.trans (h.trans (L.toMatrix'_mulVec y)))
  have ind : LinearIndependent K A.row := Matrix.mulVec_injective_iff.mp one
  obtain ⟨j,minor⟩ := some_minor_ne_zero A ind
  let P := (A.submatrix id j)ᵀ
  have unit : IsUnit P := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (by simpa only [P,det_transpose,rowMinor] using minor))
  let e := LinearEquiv.ofBijective P.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr unit,Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩
  exact ⟨j,e,fun w ↦ funext fun i ↦ congrFun (L.toMatrix'_mulVec w) (j i)⟩

private theorem affineBinary_coordinates {K : Type} [Field K] {n : ℕ}
    {F : Poly K n} (B : RationalAnisotropicBinaryPlane F) (y : Vec K n)
    (e : Vec K 2 ≃ₗ[K] Vec K 2) (s : Vec K 2) (active : B.coefficient y ≠ 0) :
    ∃ q : Vec K 6, (∀ x z : K, q 0*x^2 + q 1*x*z + q 2*z^2 = 0 → x=0 ∧ z=0) ∧
      ∀ v : Vec K 2, eval (y+B.direction (e (v-s))) F = affineBinaryValue q (v 0) (v 1) := by
  let m (u w : Vec K 2) := u ⬝ᵥ B.matrix *ᵥ w
  let c := B.coefficient y
  let H := B.linear y
  let a := e (Pi.single 0 1)
  let b := e (Pi.single 1 1)
  let d := -e s
  let q : Vec K 6 := ![c*m a a,c*(m a b+m b a),c*m b b,
    H a+c*(m d a+m a d),H b+c*(m d b+m b d),eval y F+H d+c*m d d]
  have coords (p : Vec K 2) : p 0 • a + p 1 • b = e p := by
    rw [show p 0 • a+p 1 • b = e (p 0 • Pi.single 0 1+p 1 • Pi.single 1 1) from
      (by rw [map_add,map_smul,map_smul])]
    apply congrArg e; funext i; fin_cases i <;> simp
  have scale (x z : K) : q 0*x^2 + q 1*x*z + q 2*z^2 = c*quad B.matrix (x • a + z • b) := by
    change c*m a a*x^2 + c*(m a b+m b a)*x*z + c*m b b*z^2 =
      c*((x • a+z • b) ⬝ᵥ B.matrix *ᵥ (x • a+z • b))
    simp only [m,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  refine ⟨q,?_,?_⟩
  · intro x z hz
    rw [scale] at hz
    have zero := B.anisotropic _ ((mul_eq_zero.mp hz).resolve_left active)
    have eq : e ![x,z] = 0 := (coords ![x,z]).symm.trans zero
    exact ⟨congrFun (e.map_eq_zero_iff.mp eq) 0,congrFun (e.map_eq_zero_iff.mp eq) 1⟩
  intro v
  have diff : e (v-s) = d + (v 0 • a + v 1 • b) := by rw [coords,map_sub]; dsimp only [d]; abel
  rw [B.phase,diff]
  change eval y F + H _ + c * quad B.matrix _ = _
  rw [map_add,map_add,map_smul,map_smul]
  change eval y F + (H d + (v 0*H a + v 1*H b)) +
    c*((d + (v 0 • a + v 1 • b)) ⬝ᵥ B.matrix *ᵥ (d + (v 0 • a + v 1 • b))) =
    c*m a a*(v 0)^2 + c*(m a b+m b a)*v 0*v 1 + c*m b b*(v 1)^2 +
      (H a+c*(m d a+m a d))*v 0 + (H b+c*(m d b+m b d))*v 1 + (eval y F+H d+c*m d d)
  simp only [m,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

/-- For an active translate of a descended binary block the original
integral box contains at most C(K,η) R^η zeros. The constant is independent
of the cubic, the block, its direction and the translate. -/
theorem RationalAnisotropicBinaryPlane.activeFibre_boxCount (K : Type) [Field K] [NumberField K]
    (η : ℝ) (hη : 0 < η) :
    ∃ C ≥ (1 : ℝ), ∀ {n : ℕ} {F : Poly K n} (B : RationalAnisotropicBinaryPlane F)
      (y : Vec K n) (R : ℝ), 2 ≤ R → B.coefficient y ≠ 0 →
      CardBound {x ∈ zeroBox F R | x-y ∈ B.direction.range} (C*R^η) := by
  obtain ⟨C,one,count⟩ := anisotropicBinaryConic_boxCount K η hη
  refine ⟨C,one,?_⟩
  intro n F B y R big active
  let L := B.direction
  obtain ⟨j,e,read⟩ := binary_coordinate_projection L B.injective
  let π (x : Vec K n) := x ∘ j
  obtain ⟨q,anis,values⟩ := affineBinary_coordinates B y e.symm (π y) active
  have inside (x : Vec K n) (hx : x-y ∈ B.direction.range) : y+L (e.symm (π x-π y)) = x := by
    obtain ⟨w,rep⟩ := hx
    have coord : e w = π x-π y := (read w).trans (by rw [rep]; rfl)
    rw [←coord,e.symm_apply_apply,rep]; abel
  let X := {x ∈ zeroBox F R | x-y ∈ B.direction.range}
  have maps : Set.MapsTo π X (zeroBox (affineBinaryPolynomial q) R) := by
    intro x hx
    refine ⟨⟨fun i ↦ hx.1.1.1 (j i),fun i v ↦ hx.1.1.2 (j i) v⟩,?_⟩
    rw [affineBinaryPolynomial_eval,←values,inside x hx.2,hx.1.2]
  have inject : X.InjOn π := by
    intro a ha b hb eq
    rw [←inside a ha.2,←inside b hb.2,eq]
  have bound := count q R big anis
  exact ⟨Set.Finite.of_injOn maps inject bound.1,(Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn π maps inject bound.1)).trans bound.2⟩

/-- The active original-coordinate fibres of the moving endpoint have the
uniform anisotropic conic bound. -/
theorem EndpointBinaryNormBlock.activeFibre_boxCount (K : Type) [Field K] [NumberField K]
    (η : ℝ) (hη : 0 < η) :
    ∃ C ≥ (1 : ℝ), ∀ {n f t : ℕ} {E : Endpoint K n f t} (B : EndpointBinaryNormBlock E)
      (y : Vec K n) (R : ℝ), 2 ≤ R → dot y B.coefficient ≠ 0 →
      CardBound {x ∈ zeroBox E.F R | x-y ∈ B.block} (C*R^η) := by
  obtain ⟨C,one,count⟩ := RationalAnisotropicBinaryPlane.activeFibre_boxCount K η hη
  refine ⟨C,one,?_⟩
  intro n f t E B y R big active
  have range : (frameEmbedding B.basis).range = B.block := by
    rw [frameEmbedding,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr B.basis.equivFun.symm.surjective),
      Submodule.range_subtype]
  have co : B.numberFieldPlane.coefficient y ≠ 0 := by
    change B.coefficient ⬝ᵥ y ≠ 0
    rwa [dotProduct_comm]
  simpa only [show B.numberFieldPlane.direction.range = B.block from range] using count B.numberFieldPlane y R big co

end DimensionGrowth
