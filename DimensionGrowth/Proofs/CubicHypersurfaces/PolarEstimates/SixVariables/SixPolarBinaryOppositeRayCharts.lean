/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeCritical
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryDifferentialRays
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Five-parameter polynomial charts for the rank-two opposite
incidence on a ternary differential ray. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] [Fintype k] (M : SixPolarBinaryModel k)

/-- After subtracting a kernel vector, an element of the image of a
noninjective ternary map uses only two coordinate columns. -/
theorem criticalMap_twoColumns (p : Vec k 3) (h : Vec k 2)
  (bad : ¬Function.Injective (M.criticalMap p h))
    {y : Vec k 5 × Vec k 2} (inImage : y∈(M.criticalMap p h).range) :
    ∃ (j l : Fin 3) (a b : k),M.criticalMap p h (a • Pi.single j 1+b • Pi.single l 1)=y := by
  let C := M.criticalMap p h
  obtain ⟨x,eq⟩ := inImage
  obtain ⟨u,ku,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun zero ↦ bad (LinearMap.ker_eq_bot.mp zero))
  obtain ⟨i,ni⟩ := Function.ne_iff.mp nu
  change u i≠0 at ni
  let z := x-(x i/u i) • u
  have zero : z i=0 := by simp [z,div_mul_cancel₀ _ ni]
  have read : C z=y :=
    by rw [show z=x-(x i/u i) • u from rfl,map_sub,map_smul,LinearMap.mem_ker.mp
    ku,smul_zero,sub_zero];exact eq
  have repr {m : Fin 3} (z : Vec k 3) (zm : z m=0) :
      ∃ (j l : Fin 3) (a b : k),a • Pi.single j 1+b • Pi.single l 1=z := by
    fin_cases m
    · exact ⟨1,2,z 1,z 2,by funext i;fin_cases i <;> simp [Pi.single_apply] <;> exact zm.symm⟩
    · exact ⟨0,2,z 0,z 2,by funext i;fin_cases i <;> simp [Pi.single_apply] <;> exact zm.symm⟩
    · exact ⟨0,1,z 0,z 1,by funext i;fin_cases i <;> simp [Pi.single_apply] <;> exact zm.symm⟩
  obtain ⟨j,l,a,b,r⟩ := repr z zero
  exact ⟨j,l,a,b,r ▸ read⟩

theorem criticalRay_polynomials (u : Vec k 3) (j l : Fin 3) :
    ∃ F : Fin 12 → Poly k 5, (∀ i,(F i).totalDegree≤2) ∧ ∀ (c a b : k) (h : Vec k 2),
      let y := M.criticalMap (c • u) h (a • Pi.single j 1+b • Pi.single l 1)
      (fun i ↦ eval (![c,h 0,h 1,a,b]:Vec k 5) (F i))=Fin.append (Fin.append (c • u) h)
        (Fin.append y.1 y.2) := by
  let s : Poly k 5 := X 0
  let lin (z w : k) : Poly k 5 := C z*X 3+C w*X 4
  let head (i : Fin 3) := C (u i)*s
  let normal : Fin 2 → Poly k 5 := ![X 1,X 2]
  let cross {f : ℕ} (Q : Fin f → Poly k 3) (i : Fin f) :=
    s*lin (jacobian Q u i j) (jacobian Q u i l)
  let factor := lin (M.factor (Pi.single j 1)) (M.factor (Pi.single l 1))
  let row (i : Fin 2) : Poly k 5 := C (M.matrix i 0)*X 1+C (M.matrix i 1)*X 2
  let tail (i : Fin 2) := cross M.mixed i+C (2:k)*factor*row i
  let F := Fin.append (Fin.append head normal) (Fin.append (cross M.ternary.outputs) tail)
  have linHom (z w) : (lin z w).IsHomogeneous 1 :=
    ((isHomogeneous_X k (3:Fin 5)).C_mul z).add ((isHomogeneous_X k (4:Fin 5)).C_mul w)
  have crossHom {f} (Q : Fin f → Poly k 3) (i : Fin f) : (cross Q i).IsHomogeneous 2 :=
    (isHomogeneous_X k (0:Fin 5)).mul (linHom ..)
  have rowHom (i) : (row i).IsHomogeneous 1 :=
    ((isHomogeneous_X k (1:Fin 5)).C_mul _).add ((isHomogeneous_X k (2:Fin 5)).C_mul _)
  have tailHom (i) : (tail i).IsHomogeneous 2 :=
    (crossHom _ _).add (((linHom _ _).C_mul (2:k)).mul (rowHom i))
  refine ⟨F,?_,?_⟩
  · have hd (i) : (head i).totalDegree≤2 :=
      ((isHomogeneous_X k (0:Fin 5)).C_mul (u i)).totalDegree_le.trans (by decide)
    have nd (i) : (normal i).totalDegree≤2 := by fin_cases i <;> simp [normal]
    intro i
    cases i using Fin.addCases (m:=5) (n:=7) with
    | left e => cases e using Fin.addCases (m:=3) (n:=2) <;> simp only
      [F,Fin.append_left,Fin.append_right] <;> first | exact hd _ | exact nd _
    | right e => cases e using Fin.addCases (m:=5) (n:=2) <;> simp only
      [F,Fin.append_left,Fin.append_right] <;> first | exact (crossHom _ _).totalDegree_le | exact
      (tailHom _).totalDegree_le
  intro c a b h
  let v : Vec k 5 := ![c,h 0,h 1,a,b]
  let t : Vec k 3 := a • Pi.single j 1+b • Pi.single l 1
  have fact : eval v factor=M.factor t := by simp [v,factor,lin,t];ring
  have mix {f : ℕ} (Q : Fin f → Poly k 3) (hom : ∀ i,(Q i).IsHomogeneous 2) (i : Fin f) :
      eval v (cross Q i)=(jacobian Q (c • u)).mulVecLin t i := by
    have size (m) : jacobian Q (c • u) i m=c*jacobian Q u i m := by
      change eval (c • u) (pderiv m (Q i))=c*eval u (pderiv m (Q i))
      simpa only [pow_one,smul_eq_mul] using
        (show (pderiv m (Q i)).IsHomogeneous 1 from (hom i).pderiv).eval_smul c u
    have col (m : Fin 3) : (jacobian Q (c • u)).mulVecLin (Pi.single m 1) i=jacobian Q
      (c • u) i m := by
      change (jacobian Q (c • u)).row i ⬝ᵥ Pi.single m 1=_
      simp
    simp only [t,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,col,size]
    simp [cross,v,s,lin]
    ring
  have rowEval (i) : eval v (row i)=(M.matrix *ᵥ h) i :=
    by simp [v,row,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  funext i
  cases i using Fin.addCases (m:=5) (n:=7) with
  | left e =>
    cases e using Fin.addCases (m:=3) (n:=2) with
    | left q => simp [F,head,s,v,mul_comm]
    | right q =>
      simp only [F,Fin.append_left,Fin.append_right]
      change eval v (normal q)=h q
      fin_cases q <;> simp [normal,v]
  | right e =>
    cases e using Fin.addCases (m:=5) (n:=2) with
    | left q => simp only [F,Fin.append_right,Fin.append_left];exact mix _ M.ternary.quadratic q
    | right q =>
      simp only [F,Fin.append_right]
      change eval v (tail q)=(jacobian M.mixed (c • u)).mulVecLin t q +
        M.factor t*(2*(M.matrix *ᵥ h) q)
      calc
        _ = eval v (cross M.mixed q)+(eval v (C (2:k))*eval v factor)*eval v (row q) := by
          rw [←map_mul,←map_mul,←map_add]
        _ = _ := by rw [mix _ M.homogeneous q,eval_C,fact,rowEval];ring

end DimensionGrowth.SixPolarBinaryModel
