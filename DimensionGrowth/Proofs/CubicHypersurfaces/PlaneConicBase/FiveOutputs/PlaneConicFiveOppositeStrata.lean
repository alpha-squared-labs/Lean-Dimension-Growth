/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveOppositeRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import Mathlib.Algebra.MvPolynomial.Funext

/-! Geometric rank strata of the displacement Hessian for the five-output
conic, including a rank-two conic with conjugate geometric components. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [Infinite k] [NeZero (2:k)]

omit [NeZero (2:k)] in
private theorem subset_kernel_codim {T : Type} [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    {d : ℕ} (L : Vec k 9 →ₗ[k] T) (onto : Function.Surjective L) (rank : d≤finrank k T)
    (S : Set (Vec k 9)) (inside : ∀ h∈S,L h=0) : codimAtLeast S d := by
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun] at dim
  have sub : S⊆(L.ker : Set _) := fun h hx ↦ (LinearMap.mem_ker.mpr (inside h hx))
  exact Or.inr ⟨by omega,((affineDim_mono sub).trans_eq (subspace_affineDim L.ker)).trans (by
    exact_mod_cast (show finrank k L.ker ≤ 9-d by omega))⟩

/-- On the rank-at-most-two stratum, the normal point lies in the
radical of the marked conic. If that point is nonzero, one independent
linear equation cuts the coefficient displacement. -/
theorem planeConicFive_lowPolar (M : NormalForms k 4 5) (A : Mat k 3) (sym : A.IsSymm)
    (outputs : ∀ p,M.mapValue p=planeConicFiveValues A p) (F : Poly k 9) (hom : F.IsHomogeneous 3)
    (e : Vec k 9 ≃ₗ[k] (Vec k 5 × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual)
    (h : Vec k 9) (low : (hessian F h).rank≤2) :
    let p := (e h).2
    p 0=0 ∧ A *ᵥ Fin.tail p=0 ∧ (p≠0 → ∀ z : Vec k 3,
      eval (Fin.cons 0 z) (polar M.residual p)+(e h).1 0*quad A z=0) := by
  intro p
  have cross := normalModel_displacementCrossRank M F hom e form h
  have small : (jacobian M.outputs p).rank≤1 := by dsimp [p];omega
  have hp : p 0=0 := by
    by_contra nz
    rw [planeConicFive_jacobian_offPlane M A sym outputs p nz] at small
    omega
  have rad : A *ᵥ Fin.tail p=0 := by
    by_contra live
    have two := planeConicFive_jacobian_offRadical M A sym outputs p hp live
    omega
  refine ⟨hp,rad,?_⟩
  intro nz z
  let J := jacobian M.outputs p
  let u : Vec k 4 := Fin.cons 1 (0 : Vec k 3)
  have tail (i : Fin 4) : (J *ᵥ u) i.succ=p i := by
    change (jacobian M.outputs p *ᵥ u) i.succ=_
    rw [planeConicFive_jacobian_apply M A sym outputs]
    simp [hp,u]
  have live : J≠0 := fun zero ↦ nz (funext fun i ↦ by simpa [zero] using (tail i).symm)
  let w : Vec k 4 := Fin.cons 0 z
  have ker : w∈J.mulVecLin.ker := by
    change jacobian M.outputs p *ᵥ w=0
    rw [planeConicFive_jacobian_apply M A sym outputs,rad,hp]
    funext i
    cases i using Fin.cases <;> simp [w,dot]
  have eq := normalModel_lowHessian_restriction M F hom e form h live low w ker
  rw [outputs] at eq
  simpa [w,dot,planeConicFiveValues,dotProduct,Fin.sum_univ_succ] using eq

/-- The two displacement costs follow from conic rank two, or from one
nonproportional residual polar in the radical of a rank-one conic. -/
theorem planeConicFive_polarStrata_of_condition (M : NormalForms k 4 5) (A : Mat k 3) (sym : A.IsSymm)
    (rank : 1≤A.rank) (additional : 2≤A.rank ∨ ∃ p : Vec k 3,A *ᵥ p=0 ∧ ¬∃ c : k,∀ z : Vec k 3,
      eval (Fin.cons 0 z) (polar M.residual (Fin.cons 0 p))=c*quad A z) (outputs : ∀ p,M.mapValue p=planeConicFiveValues A p)
    (F : Poly k 9) (hom : F.IsHomogeneous 3) (e : Vec k 9 ≃ₗ[k] (Vec k 5 × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual) :
    codimAtLeast {h | (hessian F h).rank≤2} 4 ∧ codimAtLeast {h | (hessian F h).rank≤4} 1 := by
  let N := (LinearMap.snd k (Vec k 5) (Vec k 4)).comp e.toLinearMap
  have onto : Function.Surjective N := fun y ↦ ⟨e.symm (0,y),congrArg Prod.snd (e.apply_symm_apply _)⟩
  let X := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 4 ↦ k) 0).comp N
  have onX : Function.Surjective X := fun c ↦ by
    obtain ⟨h,eq⟩ := onto (Pi.single 0 c)
    exact ⟨h,by change N h 0=c;rw [eq];simp⟩
  constructor
  · obtain ⟨z,hz⟩ : ∃ z : Vec k 3,quad A z≠0 := by
      by_contra! dead
      have zero : M.outputs 0=0 := MvPolynomial.funext fun x ↦ by
        have read := congrFun (outputs x) 0
        change eval x (M.outputs 0)=quad A (Fin.tail x) at read
        simpa using read.trans (dead _)
      exact M.independent.ne_zero 0 zero
    let w : Vec k 4 := Fin.cons 0 z
    let D := (dotProductEquiv k (Fin 4) (gradientAt M.residual w)).comp N
    let c := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 5 ↦ k) 0).comp ((LinearMap.fst k (Vec k 5) (Vec k 4)).comp e.toLinearMap)
    let tail := (LinearMap.funLeft k k (@Fin.succ 3)).comp N
    let Z := A.mulVecLin.rangeRestrict.comp tail
    let L := (D+quad A z • c).prod (X.prod Z)
    have ls (h) : L h=(dot (gradientAt M.residual w) (e h).2 + quad A z*(e h).1 0,
        (N h 0,A.mulVecLin.rangeRestrict (Fin.tail (N h)))) := rfl
    have sur : Function.Surjective L := by
      rintro ⟨a,b,y⟩
      obtain ⟨v,hval⟩ := y.property
      have hv : A.mulVecLin.rangeRestrict v=y := Subtype.ext hval
      let p : Vec k 4 := Fin.cons b v
      let s := (a-dot (gradientAt M.residual w) p)/quad A z
      refine ⟨e.symm (Pi.single 0 s,p),?_⟩
      rw [ls]
      change (dot _ (e (e.symm _)).2 + quad A z*(e (e.symm _)).1 0,
        ((e (e.symm _)).2 0,A.mulVecLin.rangeRestrict (Fin.tail (e (e.symm _)).2)))=_
      rw [e.apply_symm_apply]
      simp only [Pi.single_eq_same,Fin.cons_zero,Fin.tail_cons,p,hv,Prod.mk.injEq,and_true]
      dsimp [s,p]
      field_simp
      ring
    let S := {h : Vec k 9 | N h=0}
    let E (u : Vec k 3) := ((dotProductEquiv k (Fin 4) (gradientAt M.residual (Fin.cons 0 u))).comp N)+quad A u • c
    let V := ⨅ u : Vec k 3,(E u).ker
    let U := L.ker ⊓ V
    have ws := subset_kernel_codim N onto (show 4≤finrank k (Vec k 4) by simp) S (fun _ hs ↦ hs)
    have kd := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_prod,finrank_prod,
      finrank_self,finrank_range_mulVecLin] at kd
    have dimU : finrank k U≤5 := by
      rcases additional with two|⟨p,hp,obstruction⟩
      · exact (Submodule.finrank_mono (show U≤L.ker from inf_le_left)).trans (by omega)
      · let normal : Vec k 4 := Fin.cons 0 p
        let b := -(dot (gradientAt M.residual w) normal)/quad A z
        let t := e.symm (Pi.single 0 b,normal)
        have coord : e t=(Pi.single 0 b,normal) := e.apply_symm_apply _
        have inKer : t∈L.ker := by
          change L t=0
          rw [ls]
          change (dot _ (e t).2+quad A z*(e t).1 0,((e t).2 0,A.mulVecLin.rangeRestrict (Fin.tail (e t).2)))=0
          rw [coord]
          apply Prod.ext
          · change dot _ normal+quad A z*(Pi.single 0 b : Vec k 5) 0=0
            rw [Pi.single_eq_same];dsimp [b];field_simp;ring
          · exact Prod.ext rfl (Subtype.ext (by simpa [normal,Fin.tail_cons] using hp))
        have out : t∉V := by
          intro member
          apply obstruction
          refine ⟨-b,fun y ↦ ?_⟩
          have van := ((Submodule.mem_iInf _).mp member y : E y t=0)
          change dot (gradientAt M.residual (Fin.cons 0 y)) (e t).2+quad A y*(e t).1 0=0 at van
          rw [coord] at van
          simp only [Pi.single_eq_same] at van
          rw [eval_polar_eq_dot_gradient]
          change normal ⬝ᵥ gradientAt M.residual (Fin.cons 0 y)=_
          rw [dotProduct_comm]
          change dot _ normal=_ 
          linear_combination van
        have strict : U<L.ker := lt_of_le_of_ne inf_le_left (fun eq ↦ out ((eq.symm ▸ inKer : t∈U).2))
        have lt := Submodule.finrank_lt_finrank_of_lt strict
        omega
    have wt : codimAtLeast (U : Set (Vec k 9)) 4 :=
      Or.inr ⟨by decide,(subspace_affineDim U).le.trans (by exact_mod_cast dimU)⟩
    apply codim_subset _ (codimAtLeast_union ws wt) (le_refl 4)
    intro h low
    obtain ⟨plane,rad,extra⟩ := planeConicFive_lowPolar M A sym outputs F hom e form h low
    by_cases np : N h=0
    · exact Or.inl np
    · apply Or.inr
      have all (y : Vec k 3) :
          dot (gradientAt M.residual (Fin.cons 0 y)) (e h).2+quad A y*(e h).1 0=0 := by
        have eq := extra np y
        rw [eval_polar_eq_dot_gradient] at eq
        change (e h).2 ⬝ᵥ gradientAt M.residual (Fin.cons 0 y)+(e h).1 0*quad A y=0 at eq
        rw [dotProduct_comm] at eq
        rw [mul_comm (quad A y)];exact eq
      refine ⟨?_,(Submodule.mem_iInf _).mpr (fun y ↦ (all y : E y h=0))⟩
      change L h=0
      rw [ls]
      exact Prod.ext (all z) (Prod.ext plane (Subtype.ext rad))
  · apply subset_kernel_codim X onX (by simp)
    intro h low
    change (e h).2 0=0
    by_contra off
    have cross := normalModel_displacementCrossRank M F hom e form h
    rw [planeConicFive_jacobian_offPlane M A sym outputs _ off] at cross
    change (hessian F h).rank≤4 at low
    omega

/-- The two displacement costs used by the original nine-variable
opposite-scalar table are valid for every conic of rank at least two. -/
theorem planeConicFive_polarStrata (M : NormalForms k 4 5) (A : Mat k 3) (sym : A.IsSymm)
    (rank : 2≤A.rank) (outputs : ∀ p,M.mapValue p=planeConicFiveValues A p)
    (F : Poly k 9) (hom : F.IsHomogeneous 3) (e : Vec k 9 ≃ₗ[k] (Vec k 5 × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual) :
    codimAtLeast {h | (hessian F h).rank≤2} 4 ∧ codimAtLeast {h | (hessian F h).rank≤4} 1 :=
  planeConicFive_polarStrata_of_condition M A sym (by omega) (Or.inl rank) outputs F hom e form

end DimensionGrowth
