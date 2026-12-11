/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Rational rows for the hyperplane, its binary quotient, and the
additional covector on the intermediate space in the single-output case. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

def prependFlagRow {k : Type*} {m n : ℕ} (u : Vec k n) (B : Matrix (Fin m) (Fin n) k) :
    Matrix (Fin (m+1)) (Fin n) k := Matrix.of (Fin.cons u B.row)

theorem prependFlagRow_mulVec {k : Type*} [Field k] {m n : ℕ} (u : Vec k n)
    (B : Matrix (Fin m) (Fin n) k) (x : Vec k n) :
    prependFlagRow u B *ᵥ x = Fin.cons (u ⬝ᵥ x) (B *ᵥ x) := by
  funext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

theorem polarize_restricted_quadratic {k : Type} [Field k] [NeZero (2:k)] {m n : ℕ}
    (M : Mat k n) (sym : M.IsSymm) (H : Submodule k (Vec k n))
    (B : Matrix (Fin m) (Fin n) k) (Q : Mat k m) (qs : Q.IsSymm) (c : k)
    (eq : ∀ x ∈ H, x ⬝ᵥ M *ᵥ x = c * ((B *ᵥ x) ⬝ᵥ Q *ᵥ (B *ᵥ x))) :
    ∀ x ∈ H, ∀ y ∈ H, x ⬝ᵥ M *ᵥ y = c * ((B *ᵥ x) ⬝ᵥ Q *ᵥ (B *ᵥ y)) := by
  intro x hx y hy
  have sum := eq (x+y) (H.add_mem hx hy)
  simp only [mulVec_add,add_dotProduct,dotProduct_add] at sum
  rw [show y ⬝ᵥ M *ᵥ x = x ⬝ᵥ M *ᵥ y from sym.dotProduct_mulVec_comm,
    show (B *ᵥ y) ⬝ᵥ Q *ᵥ (B *ᵥ x) = (B *ᵥ x) ⬝ᵥ Q *ᵥ (B *ᵥ y) from qs.dotProduct_mulVec_comm] at sum
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination sum - eq x hx - eq y hy

private theorem fullRows_of_surjective {K : Type} [Field K] {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) K) (sur : Function.Surjective P.mulVec) :
    LinearIndependent K P.row := linearIndependent_iff_card_eq_finrank_span.mpr
      (by rw [Set.finrank, P.finrank_span_range_row, Matrix.mulVec_surjective_iff_rank_eq_card.mp sur])

/-- A binary quotient of a rational hyperplane can be extended to two
ambient rows. Together with the short normal they cut out its kernel in
the original coordinates. -/
theorem binaryHyperplane_quotientFrame {K : Type} [Field K] [NumberField K] {n : ℕ}
    (H S : Submodule K (Vec K n)) (sh : S ≤ H) (dim : finrank K H + 1 = n)
    (L : H →ₗ[K] Vec K 2) (surL : Function.Surjective L)
    (kerL : ∀ x : H, L x = 0 ↔ x.val ∈ S) :
    ∃ (a : Vec K n) (B : Matrix (Fin 2) (Fin n) K), a ≠ 0 ∧
      Height.mulHeight a ≤ planeHeight H ∧ (∀ x, a ⬝ᵥ x = 0 ↔ x ∈ H) ∧
      (∀ x : H, B *ᵥ x.val = L x) ∧ Function.Surjective (prependFlagRow a B).mulVec ∧
      (∀ x, prependFlagRow a B *ᵥ x = 0 ↔ x ∈ S) := by
  have normal : ∃ a : Vec K n, a ≠ 0 ∧ LinearMap.ker (dotProductEquiv K _ a) = H ∧
      Height.mulHeight a ≤ planeHeight H := by
    cases n with
    | zero => omega
    | succ n => exact hyperplane_exists_normal H (by omega)
  obtain ⟨a,na,ha,size⟩ := normal
  have aKer (x) : a ⬝ᵥ x = 0 ↔ x ∈ H := by rw [← ha]; rfl
  obtain ⟨T,extendL⟩ := L.exists_extend
  let B := T.toMatrix'
  have extL (x : H) : B *ᵥ x.val = L x := (T.toMatrix'_mulVec x.val).trans (DFunLike.congr_fun extendL x)
  refine ⟨a,B,na,size,aKer,extL,?_,?_⟩
  · intro t
    obtain ⟨z,hz⟩ := (LinearMap.surjective_iff_ne_zero.mpr ((dotProductEquiv K _).map_ne_zero_iff.mpr na)) (t 0)
    change a ⬝ᵥ z = t 0 at hz
    obtain ⟨x,hx⟩ := surL ((t ∘ Fin.succ) - B *ᵥ z)
    refine ⟨z+x.val,?_⟩
    rw [prependFlagRow_mulVec,dotProduct_add,(aKer _).mpr x.property,add_zero,mulVec_add,extL,hx,add_sub_cancel,hz]
    exact Fin.cons_self_tail t
  · intro x
    rw [prependFlagRow_mulVec]
    constructor
    · intro zero
      have hx : x ∈ H := (aKer x).mp (congrFun zero 0)
      exact (kerL ⟨x,hx⟩).mp ((extL ⟨x,hx⟩).symm.trans (funext fun i ↦ congrFun zero i.succ))
    · intro hx
      have hxH := sh hx
      rw [(aKer x).mpr hxH,extL ⟨x,hxH⟩,(kerL ⟨x,hxH⟩).mpr hx]
      exact funext (fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)

/-- The successive kernels of three and four rows are the two original
subspaces. On the three-row kernel the cubic Hessian restricts on the
hyperplane to the stipulated binary quadratic block. -/
theorem binaryOutput_originalFrame {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Poly K n} (hom : F.IsHomogeneous 3) {E S H : Submodule K (Vec K n)}
    (flag : oneBinaryOutput F E S H) :
    ∃ (a u : Vec K n) (B : Matrix (Fin 2) (Fin n) K) (Q : Mat K 2), a ≠ 0 ∧
      Height.mulHeight a ≤ planeHeight H ∧ Q.det ≠ 0 ∧
      let W := prependFlagRow a B
      let P := prependFlagRow u W
      LinearIndependent K W.row ∧ LinearIndependent K P.row ∧
      LinearMap.ker W.mulVecLin = S ∧ LinearMap.ker P.mulVecLin = E ∧
      ∀ v, W *ᵥ v = 0 → ∀ x y, a ⬝ᵥ x = 0 → a ⬝ᵥ y = 0 →
        x ⬝ᵥ hessian F v *ᵥ y = (2 * (u ⬝ᵥ v)) * ((B *ᵥ x) ⬝ᵥ Q *ᵥ (B *ᵥ y)) := by
  classical
  obtain ⟨es,sh,dim,L,φ,Q,surL,nφ,symQ,nQ,kerL,kerφ,output⟩ := flag
  obtain ⟨a,B,na,size,aKer,extL,surW,wKer⟩ := binaryHyperplane_quotientFrame H S sh dim L surL kerL
  obtain ⟨f,extendφ⟩ := φ.exists_extend
  let u := (dotProductEquiv K (Fin n)).symm f
  have extφ (v : S) : u ⬝ᵥ v.val = φ v := by
    have tu : dotProductEquiv K _ u = f := LinearEquiv.apply_symm_apply .. 
    exact (DFunLike.congr_fun tu v.val).trans (DFunLike.congr_fun extendφ v)
  let W := prependFlagRow a B
  let P := prependFlagRow u W
  have pKer (x : Vec K n) : P *ᵥ x = 0 ↔ x ∈ E := by
    rw [show P *ᵥ x = _ from prependFlagRow_mulVec u W x]
    constructor
    · intro zero
      have xs := (wKer x).mp (funext fun i ↦ congrFun zero i.succ)
      exact (kerφ ⟨x,xs⟩).mp ((extφ ⟨x,xs⟩).symm.trans (congrFun zero 0))
    · intro hx
      rw [(wKer x).mpr (es hx),extφ ⟨x,es hx⟩,(kerφ ⟨x,es hx⟩).mpr hx]
      exact funext (fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
  have surP : Function.Surjective P.mulVec := by
    intro t
    obtain ⟨z,hz⟩ := surW (t ∘ Fin.succ)
    obtain ⟨x,hx⟩ := (LinearMap.surjective_iff_ne_zero.mpr nφ) (t 0-u ⬝ᵥ z)
    refine ⟨z+x.val,?_⟩
    rw [show P *ᵥ _ = _ from prependFlagRow_mulVec u W _,dotProduct_add,extφ,hx,add_sub_cancel,
      mulVec_add,(wKer _).mpr x.property,add_zero,hz]
    exact Fin.cons_self_tail t
  refine ⟨a,u,B,Q,na,size,nQ,fullRows_of_surjective W surW,fullRows_of_surjective P surP,
    Submodule.ext wKer,Submodule.ext pKer,?_⟩
  intro v hv x y hx hy
  have vs : v ∈ S := (wKer v).mp hv
  apply polarize_restricted_quadratic (hessian F v) (hessian_isSymm F v) H B Q symQ (2*(u ⬝ᵥ v)) _
    x ((aKer x).mp hx) y ((aKer y).mp hy)
  intro z hz
  have polarHom : (polar F v).IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [smul_eq_C_mul]
    exact (show (pderiv i F).IsHomogeneous 2 from hom.pderiv).C_mul _
  have diag := (quadricHessian_spec polarHom).2.2 z
  rw [show quadricHessian K n (polar F v) = hessian F v from cubicHessianMap_apply hom v] at diag
  change z ⬝ᵥ hessian F v *ᵥ z = 2 * eval z (polar F v) at diag
  rw [diag, output ⟨v,vs⟩ ⟨z,hz⟩, extφ ⟨v,vs⟩,extL ⟨z,hz⟩,mul_assoc]
  rfl

end DimensionGrowth
