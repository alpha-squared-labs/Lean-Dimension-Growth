/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourMarkedLevels
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import Mathlib.Algebra.Polynomial.Roots

/-! Nonzero centres in the count for a maximal linear singular component. The complete system maps into a
quadric cone. Above a projected output the complete values lie on a
translate of the projection kernel, so the only infinite level is a
line contained in that cone. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.PlaneConicFour
variable {K : Type} [Field K]

def completeRelation (A : Mat K 3) (y : Vec K 5) : K :=
  y 0*y 1-quad A (Fin.tail (Fin.tail y))

/-- The polar of the equation of the complete image, read along a
direction of the projection kernel. -/
def relationPolar (A : Mat K 3) (d : Vec K 5) : Vec K 5 →ₗ[K] K where
  toFun y := y 0*d 1+d 0*y 1-2*dot (Fin.tail (Fin.tail d)) (A*ᵥFin.tail (Fin.tail y))
  map_add' x y := by
    change _+_ - 2*dot _ (A*ᵥ(Fin.tail (Fin.tail x)+Fin.tail (Fin.tail y)))=_
    rw [mulVec_add]
    simp only [show ∀ u v : Vec K 3,dot u v=u ⬝ᵥ v from fun _ _ ↦ rfl,dotProduct_add,Pi.add_apply]
    ring
  map_smul' c y := by
    change _+_ - 2*dot _ (A*ᵥ(c • Fin.tail (Fin.tail y)))=_
    rw [mulVec_smul]
    simp only [show ∀ u v : Vec K 3,dot u v=u ⬝ᵥ v from fun _ _ ↦ rfl,dotProduct_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem completeRelation_polar_self (A : Mat K 3) (d : Vec K 5) :
    relationPolar A d d=2*completeRelation A d := by
  change d 0*d 1+d 0*d 1-2*quad A (Fin.tail (Fin.tail d))=_
  unfold completeRelation
  ring

theorem completeRelation_translate (A : Mat K 3) (sym : A.IsSymm) (d y : Vec K 5) (t : K) :
    completeRelation A (y+t • d)=completeRelation A y+t*relationPolar A d y+
      t^2*completeRelation A d := by
  have tail : Fin.tail (Fin.tail (y+t • d))=t • Fin.tail (Fin.tail d)+Fin.tail (Fin.tail y) :=
    funext fun i ↦ add_comm _ _
  simp only [completeRelation,tail,Pencil.quad_expand A sym,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change _=y 0*y 1-quad A (Fin.tail (Fin.tail y)) + t*(y 0*d 1+d 0*y 1-
    2*dot (Fin.tail (Fin.tail d)) (A*ᵥFin.tail (Fin.tail y)))+_
  ring

theorem completeRelation_image (A : Mat K 3) (p : Vec K 4) :
    completeRelation A (planeConicFiveValues A p)=0 := by
  change quad A (Fin.tail p)*(p 0*p 0)-quad A (p 0 • Fin.tail p)=0
  rw [show quad A (p 0 • Fin.tail p)=p 0*(p 0*quad A (Fin.tail p)) from by
    let z := Fin.tail p
    change (p 0 • z) ⬝ᵥ (A *ᵥ (p 0 • z))=p 0*(p 0*(z ⬝ᵥ (A *ᵥ z)))
    rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]]
  ring

/-- A finite intersection of the output line with the quadric cone
leaves a finite level in the original normal coordinates off the plane. -/
theorem projectedLevel_finite (A : Mat K 3) (sym : A.IsSymm)
    (N : Matrix (Fin 4) (Fin 5) K) (d y : Vec K 5) (ker : N.mulVecLin.ker=K ∙ d)
    (proper : completeRelation A d≠0 ∨ relationPolar A d y≠0 ∨ completeRelation A y≠0) :
    {p : Vec K 4 | p 0≠0 ∧ N.mulVecLin (planeConicFiveValues A p)=N.mulVecLin y}.Finite := by
  let P : Polynomial K := Polynomial.C (completeRelation A y)+Polynomial.C (relationPolar A d y)*Polynomial.X+
    Polynomial.C (completeRelation A d)*Polynomial.X^2
  have degree (t : K) : P.eval t=completeRelation A (y+t • d) := by
    rw [completeRelation_translate A sym d y]
    simp only [P,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
    ring
  have nonzero : P≠0 := by
    intro hz
    have a := congrArg (fun G : Polynomial K ↦ G.coeff 2) hz
    have b := congrArg (fun G : Polynomial K ↦ G.coeff 1) hz
    have c := congrArg (fun G : Polynomial K ↦ G.coeff 0) hz
    simp [P,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] at a b c
    rcases proper with h|h|h
    · exact h a
    · exact h b
    · exact h c
  let R := {t : K | P.eval t=0}
  have finite : R.Finite := Polynomial.finite_setOfPred_isRoot nonzero
  let L := (fun t : K ↦ y+t • d) '' R
  have finL : L.Finite := finite.image (fun t ↦ y+t • d)
  apply (Set.Finite.biUnion finL (fun w _ ↦ planeConicFive_openFibre_finite A w)).subset
  intro p hp
  let w := planeConicFiveValues A p
  have diff : w-y∈N.mulVecLin.ker := by
    change N.mulVecLin (w-y)=0
    rw [map_sub,show N.mulVecLin w=N.mulVecLin y from hp.2,sub_self]
  rw [ker] at diff
  obtain ⟨t,eq⟩ := Submodule.mem_span_singleton.mp diff
  have repr : w=y+t • d := by rw [eq]; abel
  apply Set.mem_iUnion₂.mpr
  refine ⟨w,⟨t,?_,repr.symm⟩,hp.1,rfl⟩
  change P.eval t=0
  rw [degree,←repr,completeRelation_image]

end DimensionGrowth.PlaneConicFour
