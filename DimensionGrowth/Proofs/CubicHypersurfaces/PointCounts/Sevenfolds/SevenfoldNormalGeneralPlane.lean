/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalRatioDirections
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.Algebra.MvPolynomial.Funext

/-! The density and separation results for a source plane hold on
a nonempty principal open of the entire space of plane frames. A single
Jacobian minor at a fixed source vector detects this open. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {f : ℕ}

/-- A polynomial in twelve frame entries detects a dense family of
source planes which preserve every relation in the original outputs. -/
theorem quaternaryNormal_generalPlanes (M : NormalForms k 4 f) (many : 4≤f)
    (upper : ∀ y,(jacobian M.outputs y).rank≤3) :
    ∃ G : MvPolynomial (Fin 4×Fin 3) k,G≠0 ∧ ∀ A : Matrix (Fin 4) (Fin 3) k,
      eval (fun s ↦ A s.1 s.2) G≠0 → Function.Injective A.mulVecLin ∧
        LinearIndependent k (fun i ↦ linearPullback A.mulVecLin (M.outputs i)) ∧
        ∀ P : Poly k f,aeval (fun i ↦ linearPullback A.mulVecLin (M.outputs i)) P=0 ↔ aeval M.outputs P=0 := by
  classical
  obtain ⟨E,_,ind,_⟩ := quaternaryNormal_dominantPlane M many upper
  let Q i := linearPullback E (M.outputs i)
  obtain ⟨g,ng,large⟩ := fourQuadrics_genericJacobian Q (fun i ↦ homogeneous_linearPullback E (M.quadratic i)) ind many
  obtain ⟨w,nw⟩ : ∃ w : Vec k 3,eval w g≠0 := by
    by_contra! van
    exact ng (MvPolynomial.funext (fun x ↦ (van x).trans (map_zero _).symm))
  obtain ⟨a,b,nm⟩ := (flagFrame_rank_iff_minor (jacobian Q w) 3).mp (large w nw)
  let T := MvPolynomial (Fin 4×Fin 3) k
  let U : Matrix (Fin 4) (Fin 3) T := fun i j ↦ X (i,j)
  let z (i : Fin 4) : T := ∑ j,U i j*C (w j)
  let H : Matrix (Fin f) (Fin 4) T := fun i j ↦ aeval z (pderiv j (M.outputs i))
  let D := H*U
  let ev (A : Matrix (Fin 4) (Fin 3) k) := eval (fun s : Fin 4×Fin 3 ↦ A s.1 s.2)
  have evalU (A) : U.map (ev A)=A := by
    ext i j
    change eval (fun s : Fin 4×Fin 3 ↦ A s.1 s.2) (X (i,j))=A i j
    rw [eval_X]
  have mapped (A) (i) : ev A (z i)=(A*ᵥw) i := by
    simp [z,U,ev,Matrix.mulVec,dotProduct]
  have evalH (A) : H.map (ev A)=jacobian M.outputs (A*ᵥw) := by
    ext i j
    change aeval (R:=k) (fun s : Fin 4×Fin 3 ↦ A s.1 s.2) (aeval z (pderiv j (M.outputs i)))=_
    rw [comp_aeval_apply]
    change aeval (fun i ↦ ev A (z i)) (pderiv j (M.outputs i))=_
    simp only [mapped,aeval_eq_eval]
    rfl
  have spec (A : Matrix (Fin 4) (Fin 3) k) : D.map (ev A)=
      jacobian (fun i ↦ linearPullback A.mulVecLin (M.outputs i)) w := by
    change (H*U).map (ev A)=_
    rw [Matrix.map_mul,evalH,evalU]
    ext i j
    change (∑ l,gradientAt (M.outputs i) (A.mulVecLin w) l*A l j)=gradientAt (linearPullback A.mulVecLin (M.outputs i)) w j
    simpa only [Matrix.toMatrix'_mulVecLin] using (gradientAt_linearPullback A.mulVecLin (M.outputs i) w j).symm
  let G := (D.submatrix a b).det
  have good (A) : ev A G=((jacobian (fun i ↦ linearPullback A.mulVecLin (M.outputs i)) w).submatrix a b).det := by
    rw [←spec]
    exact (ev A).map_det_submatrix D a b
  have nG : G≠0 := by
    intro zero
    have h := good E.toMatrix'
    rw [zero,map_zero,LinearMap.mulVecLin_toMatrix'] at h
    exact nm h.symm
  refine ⟨G,nG,fun A nA ↦ quaternaryNormal_fullRankPlane M upper A.mulVecLin w ?_⟩
  exact (flagFrame_rank_iff_minor _ 3).mpr ⟨a,b,(good A) ▸ nA⟩

/-- Outside the four-output quadric case, restriction to a **general**
source plane is dominant and generically one-to-one. The first open is
in the full frame space, the second in each actual plane. -/
theorem quaternaryNormal_generalPlaneSeparation (M : NormalForms k 4 f) (many : 4≤f)
    (upper : ∀ y,(jacobian M.outputs y).rank≤3)
    (notQuad : ¬(f=4 ∧ ∃ P : Poly k f,P≠0 ∧ P.IsHomogeneous 2 ∧ aeval M.outputs P=0)) :
    ∃ G : MvPolynomial (Fin 4×Fin 3) k,G≠0 ∧ ∀ A : Matrix (Fin 4) (Fin 3) k,
      eval (fun s ↦ A s.1 s.2) G≠0 → Function.Injective A.mulVecLin ∧
        (∀ P : Poly k f,aeval (fun i ↦ linearPullback A.mulVecLin (M.outputs i)) P=0 ↔ aeval M.outputs P=0) ∧
        ∃ S : Poly k 3,S≠0 ∧ ∀ x y : Vec k 3,eval x S≠0 → eval y S≠0 →
          ∀ c : k,c≠0 → M.mapValue (A*ᵥx)=c • M.mapValue (A*ᵥy) → ∃ b : k,b≠0 ∧ x=b • y := by
  obtain ⟨G,nG,planes⟩ := quaternaryNormal_generalPlanes M many upper
  refine ⟨G,nG,fun A h ↦ ?_⟩
  obtain ⟨inj,ind,transfer⟩ := planes A h
  exact ⟨inj,transfer,quaternaryNormal_restrictedSeparation M many A.mulVecLin ind transfer notQuad⟩

end DimensionGrowth
