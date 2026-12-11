/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryProjectionCentre
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareCentre
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernarySquareModel
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Isomorphisms

/-! At a common projective zero of five ternary quadrics the kernel
of projection is the square of that point. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

private def omitLastSquare : Fin 5 → Fin 6 := ![0,1,3,2,4]

def ternarySquareCentreNormalForms (k : Type) [Field k] : NormalForms k 3 5 :=
  let Q := squareNormalForms k
  ⟨Q.outputs ∘ omitLastSquare,fun i ↦ Q.quadratic _,Q.independent.comp omitLastSquare
    (by decide : Function.Injective omitLastSquare),0,isHomogeneous_zero _ _ _⟩

theorem ternarySquareCentreNormalForms_value (x : Vec k 3) :
    (ternarySquareCentreNormalForms k).mapValue x=ternarySquareCentreMap x := by
  funext i
  change eval x (sixTernarySquare X (omitLastSquare i))=_
  rw [square_eval]
  fin_cases i <;> simp [sixTernarySquare,omitLastSquare,ternarySquareCentreMap,pow_two,mul_comm]

private theorem sendBaseToAxis (u : Vec k 3) (nu : u≠0) :
    ∃ S : Vec k 3 ≃ₗ[k] Vec k 3, S u=![0,0,1] := by
  let w : Vec k 3 := ![0,0,1]
  have nw : w≠0 := fun z ↦ one_ne_zero (congrFun z 2)
  let U := LinearEquiv.toSpanNonzeroSingleton k _ u nu
  let W := LinearEquiv.toSpanNonzeroSingleton k _ w nw
  obtain ⟨S,e⟩ := Submodule.exists_linearEquiv_restrict_eq (U.symm.trans W)
  have eq : ((W 1).val : Vec k 3)=S (U 1).val := by simpa only [LinearEquiv.trans_apply,U.symm_apply_apply] using e (U 1)
  refine ⟨S,?_⟩
  simpa [U,W,w] using eq.symm

private theorem pullbackEquiv_injective {n : ℕ} (S : Vec k n ≃ₗ[k] Vec k n) :
    Function.Injective (linearPullback S.toLinearMap) := by
  let φ := linearPullback S.toLinearMap
  let ρ := linearPullback S.symm.toLinearMap
  have inverse : ρ.comp φ=AlgHom.id k (Poly k n) := by
    apply MvPolynomial.algHom_ext
    intro i
    change ρ (φ (X i))=X i
    apply sub_eq_zero.mp
    obtain ⟨v,repr⟩ := homogeneous_one ((homogeneous_linearPullback S.symm.toLinearMap
      (homogeneous_linearPullback S.toLinearMap (isHomogeneous_X k i))).sub (isHomogeneous_X k i))
    have zero (j : Fin n) : v j=0 := by
      have eq := congrArg (eval (Pi.single j (1:k))) repr
      simpa [eval_linearPullback,linForm,Pi.single_apply] using eq.symm
    rw [show ρ (φ (X i))-X i=linForm v from repr,linForm]
    simp [zero]
  intro f g eq
  have same : (ρ.comp φ) f=(ρ.comp φ) g := congrArg ρ eq
  rwa [inverse] at same

/-- A system with a rational base point admits a single invertible source and
output transformation to the five standard monomials omitting z². -/
theorem fiveTernary_basePoint_coordinates (M : NormalForms k 3 5) (base : M.base.Nonempty) :
    ∃ (S : Vec k 3 ≃ₗ[k] Vec k 3) (T : Vec k 5 ≃ₗ[k] Vec k 5),
      ∀ x, T (M.mapValue x)=ternarySquareCentreMap (S x) := by
  obtain ⟨u,hu⟩ := base
  obtain ⟨S,axis⟩ := sendBaseToAxis u.rep u.rep_ne_zero
  let Q := ternarySquareCentreNormalForms k
  let φ := linearPullback S.toLinearMap
  have inj : Function.Injective φ := pullbackEquiv_injective S
  let G : NormalForms k 3 5 := ⟨φ ∘ Q.outputs,fun i ↦ homogeneous_linearPullback _ (Q.quadratic i),
    Q.independent.map' φ.toLinearMap (LinearMap.ker_eq_bot.mpr inj),0,isHomogeneous_zero _ _ _⟩
  have gval (x : Vec k 3) : G.mapValue x=ternarySquareCentreMap (S x) := by
    refine (funext (fun i ↦ eval_linearPullback S.toLinearMap x (Q.outputs i))).trans (ternarySquareCentreNormalForms_value _)
  obtain ⟨L,c,onto,nc,ker,values⟩ := fiveTernary_projectionCentre M
  obtain ⟨J,_,surj,_,_,read⟩ := fiveTernary_projectionCentre G
  have nSq : sixTernarySquare u.rep≠0 := by
    intro z
    apply u.rep_ne_zero
    funext i
    fin_cases i
    · exact (mul_self_eq_zero.mp (congrFun z 0))
    · exact (mul_self_eq_zero.mp (congrFun z 3))
    · exact (mul_self_eq_zero.mp (congrFun z 5))
  have centre : k ∙ sixTernarySquare u.rep=L.ker := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show L (sixTernarySquare u.rep)=0 from (values _).trans hu))
    (by rw [ker,finrank_span_singleton nc,finrank_span_singleton nSq])
  have van : J (sixTernarySquare u.rep)=0 := by rw [read,gval,axis]; ext i;fin_cases i <;> simp [ternarySquareCentreMap]
  have sub : L.ker≤J.ker := by rwa [←centre,Submodule.span_singleton_le_iff_mem]
  let U := L.liftOfSurjective onto ⟨J,sub⟩
  have desc (b : Vec k 6) : U (L b)=J b := LinearMap.equivOfSurjective_apply onto sub
  have surU : Function.Surjective U := by
    intro y
    obtain ⟨b,eq⟩ := surj y
    exact ⟨L b,(desc b).trans eq⟩
  refine ⟨S,LinearEquiv.ofBijective U ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr surU,surU⟩,fun x ↦ ?_⟩
  change U (M.mapValue x)=_
  rw [←values,desc,read,gval]

end DimensionGrowth
