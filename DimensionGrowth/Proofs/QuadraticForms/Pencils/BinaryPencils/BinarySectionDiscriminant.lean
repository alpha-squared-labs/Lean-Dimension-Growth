/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryCubicHessianDiscriminant
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputLift
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Two successive bordered determinants compute the discriminant of a
squarefree binary cubic on a hyperplane in original Plücker coordinates. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- The determinant on the quotient of a ternary linear matrix is
quadratic in its point. -/
def binaryBorderQuadratic (a : Vec k 3) (L : Fin 3 → Fin 3 → Vec k 3 →ₗ[k] k) :
    QuadraticForm k (Vec k 3) :=
  ∑ i : Fin 3, ∑ j : Fin 3, ((-1:k)^(i.val+j.val)*a i*a j) •
    (let l (x y : Fin 2) := L (binaryComplementPair i x) (binaryComplementPair j y)
     QuadraticMap.linMulLin (l 0 0) (l 1 1) - QuadraticMap.linMulLin (l 0 1) (l 1 0))

theorem binaryBorderQuadratic_apply (a : Vec k 3) (L : Fin 3 → Fin 3 → Vec k 3 →ₗ[k] k) (x : Vec k 3) :
    binaryBorderQuadratic a L x = binaryBorder a (Matrix.of fun i j ↦ L i j x) := by
  simp [binaryBorderQuadratic,binaryBorder,QuadraticMap.linMulLin_apply,Matrix.det_fin_two]

/-- The linear Hessian pencil on a three-column section, before any
restriction to the hyperplane. -/
def sectionHessianEntry (F : Poly k n) (d : Fin 3 → Fin n) (i j : Fin 3) : Vec k 3 →ₗ[k] k :=
  (LinearMap.proj (d j)).comp ((LinearMap.proj (d i)).comp ((cubicHessianMap F).comp (binaryColumnMap d)))

theorem sectionHessianEntry_apply {F : Poly k n} (hom : F.IsHomogeneous 3) (d : Fin 3 → Fin n)
    (z : Vec k 3) : Matrix.of (fun i j ↦ sectionHessianEntry F d i j z) =
      (hessian F (binaryColumnMap d z)).submatrix d d := by
  ext i j
  exact congrArg (fun M : Mat k n ↦ M (d i) (d j)) (cubicHessianMap_apply hom _)

def sectionBorderQuadratic (a : Vec k n) (F : Poly k n) (d : Fin 3 → Fin n) : QuadraticForm k (Vec k 3) :=
  binaryBorderQuadratic (a ∘ d) (sectionHessianEntry F d)

def sectionBorderDiscriminant (a : Vec k n) (F : Poly k n) (d : Fin 3 → Fin n) : k :=
  binaryBorder (a ∘ d) (LinearMap.BilinForm.toMatrix' (sectionBorderQuadratic a F d).polarBilin)

theorem hessian_doublePolar {m : ℕ} (F : Poly k m) (x y z : Vec k m) :
    x ⬝ᵥ hessian F z *ᵥ y = eval z (polar (polar F y) x) := by
  simp only [dotProduct,hessian,Matrix.mulVec,Matrix.of_apply,polar,smul_eq_C_mul,map_sum,pderiv_C_mul,map_mul,eval_C,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Values on a linear space determine the restricted Hessian tensor
in all three slots, over the given infinite ground field. -/
theorem hessian_of_linearRestriction [Infinite k] {m : ℕ} (F : Poly k n) (G : Poly k m)
    (B : Matrix (Fin m) (Fin n) k) (H : Submodule k (Vec k n))
    (eq : ∀ x ∈ H, eval x F = eval (B *ᵥ x) G) (x y z : Vec k n)
    (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H) :
    x ⬝ᵥ hessian F z *ᵥ y = (B *ᵥ x) ⬝ᵥ hessian G (B *ᵥ z) *ᵥ (B *ᵥ y) := by
  obtain ⟨r,left⟩ := H.subtype.exists_leftInverse_of_injective H.ker_subtype
  let T := H.subtype.comp r
  have fixed (u) (hu : u ∈ H) : T u = u := congrArg Subtype.val (DFunLike.congr_fun left (⟨u,hu⟩ : H))
  have pull : linearPullback T F = linearPullback (B.mulVecLin.comp T) G := by
    apply MvPolynomial.funext
    intro u
    rw [eval_linearPullback,eval_linearPullback]
    exact eq (T u) (r u).property
  have second := congrArg (fun P ↦ eval z (polar (polar P y) x)) pull
  simp only [polar_linearPullback,eval_linearPullback,LinearMap.comp_apply,Matrix.mulVecLin_apply] at second
  rw [hessian_doublePolar,hessian_doublePolar]
  simpa only [fixed x hx,fixed y hy,fixed z hz] using second

/-- If the cubic is binary and squarefree on the original hyperplane,
all bordered determinants are the same nonzero scalar times the sixth
powers of the three-row minors. -/
theorem squarefreeBinary_sectionIdentity [CharZero k] (a : Vec k n)
    (B : Matrix (Fin 2) (Fin n) k) (F : Poly k n) (G : Poly k 2)
    (hom : F.IsHomogeneous 3) (ghom : G.IsHomogeneous 3) (sq : Squarefree (geometric G))
    (values : ∀ x : Vec k n, a ⬝ᵥ x = 0 → eval x F = eval (B *ᵥ x) G) :
    ∃ δ : k, δ ≠ 0 ∧ ∀ d : Fin 3 → Fin n,
      sectionBorderDiscriminant a F d = δ*(rowMinor (prependFlagRow a B) d)^6 := by
  obtain ⟨Q,sym,nQ,diag⟩ := squarefreeBinary_hessianDiscriminant ghom sq
  refine ⟨Q.det,nQ,fun d ↦ ?_⟩
  let w := a ∘ d
  let N := B.submatrix id d
  let W := prependFlagRow a B
  let p := rowMinor W d
  let h := sectionBorderQuadratic a F d
  have minor : (Matrix.of (Fin.cons w N.row)).det = p := by
    apply congrArg Matrix.det
    ext i j
    exact Fin.cases rfl (fun _ ↦ rfl) i
  have kernel (z : Vec k 3) (hz : w ⬝ᵥ z = 0) : a ⬝ᵥ binaryColumnMap d z = 0 :=
    (binaryColumnMap_dot d a z).trans hz
  have inside (z : Vec k 3) : B *ᵥ binaryColumnMap d z = N *ᵥ z := binaryColumnMap_mulVec d id B z
  have restricted (z : Vec k 3) (hz : w ⬝ᵥ z = 0) :
      h z = (hessian G (N *ᵥ z)).det * p^2 := by
    rw [show h z = _ from binaryBorderQuadratic_apply w (sectionHessianEntry F d) z,sectionHessianEntry_apply hom]
    have base (x y : Vec k 3) (hx : w ⬝ᵥ x = 0) (hy : w ⬝ᵥ y = 0) :
        x ⬝ᵥ (hessian F (binaryColumnMap d z)).submatrix d d *ᵥ y =
          (1:k)*((N *ᵥ x) ⬝ᵥ hessian G (N *ᵥ z) *ᵥ (N *ᵥ y)) := by
      let H := LinearMap.ker (dotProductEquiv k _ a)
      have t := hessian_of_linearRestriction F G B H values (binaryColumnMap d x)
        (binaryColumnMap d y) (binaryColumnMap d z) (kernel x hx) (kernel y hy) (kernel z hz)
      simpa only [inside,binaryColumnMap_pair,one_mul] using t
    simpa only [one_pow,one_mul,minor] using binaryBorder_of_restriction _ _ _ _ _ base
  let M := LinearMap.BilinForm.toMatrix' h.polarBilin
  have repr (x y : Vec k 3) : x ⬝ᵥ M *ᵥ y = h.polarBilin x y := by
    rw [← Matrix.toBilin'_apply',show M = _ from rfl,Matrix.toBilin'_toMatrix']
  have sM : M.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp only [M,LinearMap.BilinForm.toMatrix'_apply,QuadraticMap.polarBilin_apply_apply]
    exact QuadraticMap.polar_comm _ _ _
  have pair (x y : Vec k 3) (hx : w ⬝ᵥ x = 0) (hy : w ⬝ᵥ y = 0) :
      x ⬝ᵥ M *ᵥ y = p^2*((N *ᵥ x) ⬝ᵥ Q *ᵥ (N *ᵥ y)) := by
    apply polarize_restricted_quadratic M sM (LinearMap.ker (dotProductEquiv k _ w)) N Q sym (p^2) _ x hx y hy
    intro z hz
    rw [repr,QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar_self,two_nsmul,restricted z hz,diag]
    ring
  have final := binaryBorder_of_restriction _ _ _ _ _ pair
  rw [minor] at final
  change binaryBorder w M = Q.det * p^6
  rw [final]
  ring

end DimensionGrowth
