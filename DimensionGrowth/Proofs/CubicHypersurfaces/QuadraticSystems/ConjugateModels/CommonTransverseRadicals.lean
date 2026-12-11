/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.FieldExtensions.ConjugateBoundaryFactors
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! All the normal flags on one geometric hyperplane use restrictions
of a single ground-field Hessian. Consequently their radicals have
the Galois covariance needed when permuting the singular spaces. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Radical of the restriction of a bilinear form to the given plane. -/
def restrictedMatrixRadical (M : Mat k n) (S : Submodule k (Vec k n)) :
    Submodule k (Vec k n) := S ⊓ (coordinateAnnihilator S).comap M.mulVecLin

theorem mem_restrictedMatrixRadical (M : Mat k n) (S : Submodule k (Vec k n)) (x : Vec k n) :
    x ∈ restrictedMatrixRadical M S ↔ x ∈ S ∧ ∀ z ∈ S, dot z (M *ᵥ x) = 0 := by
  change x ∈ S ∧ M *ᵥ x ∈ coordinateAnnihilator S ↔ _
  rw [mem_coordinateAnnihilator]
  change (_ ∧ ∀ z ∈ S, (M *ᵥ x) ⬝ᵥ z = 0) ↔ (_ ∧ ∀ z ∈ S, z ⬝ᵥ M *ᵥ x = 0)
  simp only [dotProduct_comm (M *ᵥ x)]

private theorem hessian_map (L : Type) [Field L] (φ : k →+* L) (P : Poly k n) :
    (quadricHessian k n P).map φ = quadricHessian L n (MvPolynomial.map φ P) := by
  ext i j
  change φ (eval 0 (pderiv j (pderiv i P))) = eval 0 (pderiv j (pderiv i (MvPolynomial.map φ P)))
  simp [pderiv_map,eval_zero]

/-- One transverse coordinate works for every flag on the given
hyperplane. The matrix belongs to the original field even if the
hyperplane and the flags only exist over its algebraic closure. -/
theorem normalFlags_commonTransverseMatrix_of_odd {K : Type} [Field K] [NeZero (2:Alg K)] (F : Poly K n)
    (cubic : F.IsHomogeneous 3) (H : Submodule (Alg K) (Vec (Alg K) n))
    (rank : finrank (Alg K) H + 1 = n) :
    ∃ (j : Fin n), ∀ (A S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
      normalFlag (geometric F) A S H R →
      A = restrictedMatrixRadical ((quadricHessian K n (pderiv j F)).map (algebraMap K (Alg K))) S := by
  classical
  have outside : ∃ j : Fin n, Pi.single j (1:Alg K) ∉ H := by
    by_contra! all
    have full : ⊤ ≤ H := by
      rw [← (Pi.basisFun (Alg K) (Fin n)).span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      simpa [Pi.basisFun_apply] using all j
    rw [top_unique full,finrank_top,finrank_fin_fun] at rank
    omega
  obtain ⟨j,hj⟩ := outside
  refine ⟨j,?_⟩
  intro A S R flag
  obtain ⟨_,_,_,y,Q,_,sym,hyper,gradient,rad,_⟩ := flag
  have ny : y j ≠ 0 := by
    intro z; apply hj
    change (Pi.single j (1 : Alg K) : Vec (Alg K) n) ∈ (H : Set (Vec (Alg K) n))
    rw [hyper]; change dot y (Pi.single j 1) = 0
    simp [dot,Pi.single_apply,z]
  let P := pderiv j (geometric F)
  let M := quadricHessian (Alg K) n P
  have hP : P.IsHomogeneous 2 := (cubic.map _).pderiv
  obtain ⟨sm,_,values⟩ := quadricHessian_spec hP
  have diag (x : Vec (Alg K) n) (hx : x ∈ S) :
      x ⬝ᵥ M *ᵥ x = (2*y j) * (((1 : Mat (Alg K) n) *ᵥ x) ⬝ᵥ Q *ᵥ (1 *ᵥ x)) := by
    change quad M x = _
    rw [values,show eval x P = quad Q x * y j from gradient x hx j,one_mulVec]
    change 2 * (quad Q x * y j) = (2*y j)*quad Q x
    ring
  have pair (x : Vec (Alg K) n) (hx : x ∈ S) (z : Vec (Alg K) n) (hz : z ∈ S) :
      dot z (M *ᵥ x) = (2*y j) * dot z (Q *ᵥ x) := by
    change z ⬝ᵥ M *ᵥ x = (2*y j) * (z ⬝ᵥ Q *ᵥ x)
    simpa only [one_mulVec] using polarize_restricted_quadratic M sm S 1 Q sym (2*y j) diag z hz x hx
  have eq : (quadricHessian K n (pderiv j F)).map (algebraMap K (Alg K)) = M := by
    rw [hessian_map]; change _ = quadricHessian _ _ (pderiv j (MvPolynomial.map _ F)); rw [pderiv_map]
  rw [eq]
  ext x
  change x ∈ (A : Set _) ↔ _
  rw [rad,mem_restrictedMatrixRadical]
  change (x ∈ S ∧ ∀ z ∈ S, dot z (Q *ᵥ x) = 0) ↔ _
  exact and_congr_right fun hx ↦ forall_congr' fun z ↦ forall_congr' fun hz ↦
    (by rw [pair x hx z hz,mul_eq_zero,or_iff_right (mul_ne_zero (NeZero.ne (2:Alg K)) ny)])

theorem normalFlags_commonTransverseMatrix {K : Type} [Field K] [CharZero K] (F : Poly K n)
    (cubic : F.IsHomogeneous 3) (H : Submodule (Alg K) (Vec (Alg K) n))
    (rank : finrank (Alg K) H + 1 = n) :
    ∃ (j : Fin n), ∀ (A S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
      normalFlag (geometric F) A S H R →
      A = restrictedMatrixRadical ((quadricHessian K n (pderiv j F)).map (algebraMap K (Alg K))) S :=
  normalFlags_commonTransverseMatrix_of_odd F cubic H rank

theorem restrictedMatrixRadical_conjugate {K : Type} [Field K] (M : Mat K n)
    (S : Submodule (Alg K) (Vec (Alg K) n)) (σ : Alg K ≃ₐ[K] Alg K) :
    geometricPlaneAction n σ (restrictedMatrixRadical (M.map (algebraMap K (Alg K))) S) =
      restrictedMatrixRadical (M.map (algebraMap K (Alg K))) (geometricPlaneAction n σ S) := by
  let B := M.map (algebraMap K (Alg K))
  let f := extendVec (n := n) σ.toRingHom
  have maps (P : Submodule (Alg K) (Vec (Alg K) n)) (x : Vec (Alg K) n) :
      f x ∈ geometricPlaneAction n σ P ↔ x ∈ P := by
    constructor
    · rintro ⟨z,hz,e⟩
      exact (show z = x from funext fun j ↦ σ.injective (congrFun e j)) ▸ hz
    · exact fun hx ↦ ⟨x,hx,rfl⟩
  have fixed : B.map σ.toRingHom = B := by ext i j; exact σ.commutes _
  have value (x z : Vec (Alg K) n) : σ (dot z (B *ᵥ x)) = dot (f z) (B *ᵥ f x) := by
    change σ.toRingHom (z ⬝ᵥ B *ᵥ x) = _
    rw [σ.toRingHom.map_dotProduct,show σ.toRingHom ∘ (B *ᵥ x) = B.map σ.toRingHom *ᵥ f x from
      funext (σ.toRingHom.map_mulVec B x),fixed]
    rfl
  ext u
  obtain ⟨x,rfl⟩ : ∃ x, f x = u := ⟨extendVec σ.symm.toRingHom u,funext fun j ↦ σ.apply_symm_apply (u j)⟩
  change f x ∈ geometricPlaneAction n σ (restrictedMatrixRadical B S) ↔ _
  rw [maps,mem_restrictedMatrixRadical,mem_restrictedMatrixRadical,maps]
  refine and_congr_right fun _ ↦ ⟨?_,?_⟩
  · rintro orth _ ⟨z,hz,rfl⟩
    exact (value x z).symm.trans ((congrArg σ (orth z hz)).trans σ.map_zero)
  · intro orth z hz
    apply σ.injective
    exact (value x z).trans ((orth (f z) ((maps S z).mpr hz)).trans σ.map_zero.symm)

end DimensionGrowth
