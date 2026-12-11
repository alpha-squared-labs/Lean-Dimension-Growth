/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryQuadricSystems
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.SmoothConicFrames
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Degrees

/-! A fixed pair in a four-dimensional ternary quadratic system gives a
degree-six test on the base plane. Off this test the pencil member
through the point is a geometrically integral conic. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def quadricHessian (k : Type) [Field k] (n : ℕ) : Poly k n →ₗ[k] Mat k n :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦ (aeval (R := k) (0 : Vec k n)).toLinearMap.comp
    ((pderiv j).toLinearMap.comp (pderiv i).toLinearMap)

theorem quadricHessian_spec {Q : Poly k n} (hom : Q.IsHomogeneous 2) :
    let A := quadricHessian k n Q
    A.IsSymm ∧ (∀ i, pderiv i Q = linForm (A i)) ∧ ∀ x, quad A x = 2*eval x Q := by
  obtain ⟨A,sym,grad,val⟩ := quadric_gradient hom
  have eq : quadricHessian k n Q = A := by
    ext i j
    change eval 0 (pderiv j (pderiv i Q)) = A i j
    rw [grad,pderiv_linForm,eval_C]
  simpa only [eq] using And.intro sym (And.intro grad val)

theorem ternaryHessian_geoForm {Q : Poly k 3} (hom : Q.IsHomogeneous 2)
    (det : (quadricHessian k 3 Q).det ≠ 0) : geoForm 2 Q := by
  let ι := algebraMap k (Alg k)
  let A := quadricHessian k 3 Q
  have grad := (quadricHessian_spec hom).2.1
  have reg : (A.map ι).det ≠ 0 := fun h ↦ ((map_ne_zero ι).mpr det) ((ι.map_det A).trans h)
  refine ⟨hom,ternaryQuadric_irreducible_of_smooth _ (hom.map ι) ?_⟩
  intro x hx
  have zero : (A.map ι) *ᵥ x = 0 := by
    funext i
    have h := hx.2 i
    change eval x (pderiv i (MvPolynomial.map ι Q)) = 0 at h
    simpa [pderiv_map,grad i,linForm,Matrix.mulVec,dotProduct,A] using h
  exact Matrix.mulVec_injective_of_det_ne_zero reg (zero.trans (Matrix.mulVec_zero _).symm)

private def pencilTest {Q R : Poly k 3} (A C' : Mat k 3) : Poly k 3 :=
  (Matrix.of fun i j ↦ R*MvPolynomial.C (A i j)-Q*MvPolynomial.C (C' i j)).det

private theorem pencilTest_value (Q R : Poly k 3) (A D : Mat k 3) (y : Vec k 3) :
    eval y (pencilTest (Q := Q) (R := R) A D) = (eval y R • A-eval y Q • D).det := by
  rw [pencilTest,RingHom.map_det]
  congr 1
  ext i j
  change eval y (_*C _-_*C _) = _
  simp [Matrix.sub_apply,Matrix.smul_apply]

/-- Modulo the first conic the test is det(A) times the cube of the
second equation. This proves properness even for an anisotropic conic. -/
private theorem pencilTest_ne_zero (Q R : Poly k 3) (A D : Mat k 3) (reg : A.det ≠ 0)
    (prime : Irreducible Q) (proper : ¬ Q ∣ R) : pencilTest (Q := Q) (R := R) A D ≠ 0 := by
  let I := Ideal.span {Q}
  have : I.IsPrime := (Ideal.span_singleton_prime prime.ne_zero).mpr prime.prime
  let φ := Ideal.Quotient.mk I
  let ι : k →+* (Poly k 3 ⧸ I) := φ.comp C
  have z : φ Q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have nr : φ R ≠ 0 := fun h ↦ proper (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have nd : (A.map ι).det ≠ 0 := fun h ↦ ((map_ne_zero ι).mpr reg) ((ι.map_det A).trans h)
  have eq : φ (pencilTest (Q := Q) (R := R) A D) = (φ R • A.map ι).det := by
    rw [pencilTest,RingHom.map_det]
    congr 1
    ext i j
    change φ (_*C _-_*C _) = φ R*ι (A i j)
    rw [map_sub,map_mul,map_mul,z,zero_mul,sub_zero]
    rfl
  intro zero
  rw [zero,map_zero,Matrix.det_smul] at eq
  exact (mul_ne_zero (pow_ne_zero _ nr) nd) eq.symm

theorem ternarySystem_regularPencil [CharZero k] (Q : Vec k 4 →ₗ[k] Poly k 3)
    (inj : Function.Injective Q) (hom : ∀ v, (Q v).IsHomogeneous 2) :
    ∃ E : Poly k 3, E ≠ 0 ∧ E.totalDegree ≤ 6 ∧
      ∀ y : Vec k 3, eval y E ≠ 0 → ∃ v, eval y (Q v) = 0 ∧ (quadricHessian k 3 (Q v)).det ≠ 0 := by
  let A := (quadricHessian k 3).comp Q
  have ai : Function.Injective A := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro v zero
    apply inj
    rw [map_zero]
    apply MvPolynomial.funext
    intro z
    have diag := (quadricHessian_spec (hom v)).2.2 z
    change quad (A v) z = 2*eval z (Q v) at diag
    simpa [zero,quad,dot,two_ne_zero] using diag.symm))
  obtain ⟨u,reg⟩ := ternarySystem_invertible A ai (fun v ↦ (quadricHessian_spec (hom v)).1)
  have geo := ternaryHessian_geoForm (hom u) reg
  have pr := geo.irreducible
  let U := Submodule.span k {u}
  have du : finrank k U ≤ 1 := by simpa [U] using finrank_span_le_ncard (R := k) {u} (Set.finite_singleton _)
  obtain ⟨v,hv⟩ := SetLike.exists_notMem_of_ne_top U (by
    intro eq
    rw [eq,finrank_top,finrank_fin_fun] at du
    omega)
  have nv : Q v ≠ 0 := fun z ↦ hv (by rw [inj (z.trans Q.map_zero.symm)]; exact U.zero_mem)
  have nd : ¬ Q u ∣ Q v := by
    rintro ⟨T,eq⟩
    have nz := right_ne_zero_of_mul (eq ▸ nv)
    have deg := (hom v).totalDegree nv
    rw [eq,totalDegree_mul_of_isDomain pr.ne_zero nz,(hom u).totalDegree pr.ne_zero] at deg
    have c := totalDegree_eq_zero_iff_eq_C.mp (show T.totalDegree = 0 by omega)
    apply hv
    apply Submodule.mem_span_singleton.mpr
    refine ⟨T.coeff 0,inj ?_⟩
    rw [map_smul,eq,smul_eq_C_mul,mul_comm,← c]
  let E := pencilTest (Q := Q u) (R := Q v) (A u) (A v)
  have ne := pencilTest_ne_zero (Q u) (Q v) (A u) (A v) reg pr nd
  have deg : E.totalDegree ≤ 6 := by
    apply (totalDegree_det_le (d := 2) _).trans (by decide)
    intro i j
    apply (totalDegree_sub ..).trans
    exact max_le ((totalDegree_mul ..).trans (by simpa only [totalDegree_C,add_zero] using (hom v).totalDegree_le))
      ((totalDegree_mul ..).trans (by simpa only [totalDegree_C,add_zero] using (hom u).totalDegree_le))
  refine ⟨E,ne,deg,?_⟩
  intro y ok
  let t := eval y (Q v) • u-eval y (Q u) • v
  refine ⟨t,?_,?_⟩
  · simp [t,smul_eq_C_mul,mul_comm]
  · change (A t).det ≠ 0
    rw [show A t = eval y (Q v) • A u-eval y (Q u) • A v by simp [t],← pencilTest_value]
    exact ok

end DimensionGrowth
