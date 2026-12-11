/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalCompatibilityPolynomial
import all DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalCompatibilityPolynomial
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPolynomials
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilSplitModelExtension

/-! Base change of the full set of principal-chart compatibility equations.
Their simultaneous vanishing is the original tangent-image condition. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil
variable {k K : Type} [Field k] [Field K] {N r : ℕ}

theorem principalCompatibilityForm_map (P : Pencil k N) (I : Fin r ↪ Fin N) (F : Poly k (N+2)) (i : Fin N)
    (ι : k →+* K) : MvPolynomial.map ι (principalCompatibilityForm P I F i)=
      principalCompatibilityForm (P.mapCoefficients ι) I (MvPolynomial.map ι F) i := by
  let A := P.mapCoefficients ι
  let Q := principalPencil P I
  let B := principalPencil A I
  let η : Poly k 2 →+* Poly K 2 := MvPolynomial.map ι
  have pencil {m : ℕ} (R : Pencil k m) : (pencilPolynomial R).map η=pencilPolynomial (R.mapCoefficients ι) := by
    ext i j;simp [η,pencilPolynomial,Pencil.mapCoefficients]
  have bp : (pencilPolynomial Q).map η=pencilPolynomial B := by rw [pencil];rfl
  have det : η (pencilPolynomial Q).det=(pencilPolynomial B).det := (RingHom.map_det ..).trans (congrArg Matrix.det bp)
  have adj (a b : Fin r) : η ((pencilPolynomial Q).adjugate a b)=(pencilPolynomial B).adjugate a b := by
    have eq := η.map_adjugate (pencilPolynomial Q)
    change _=((pencilPolynomial Q).map η).adjugate at eq
    rw [bp] at eq;exact congrFun (congrFun eq a) b
  have entry (a b : Fin N) : η ((pencilPolynomial P) a b)=(pencilPolynomial A) a b := congrFun (congrFun (pencil P) a) b
  have uMap : MvPolynomial.map ι (u k N)=u K N := by simp [u,sigma,rho,normalScalar]
  have tangent (j : Fin N) : MvPolynomial.map ι (tangentLinear F P j)=tangentLinear (MvPolynomial.map ι F) A j := by
    simp [tangentLinear,uMap,grad,map_rename,pderiv_map,A,Pencil.mapCoefficients]
  simp only [principalCompatibilityForm,map_sub,map_mul,map_sum,map_rename,tangent,show principalPencil P I=Q from rfl]
  change rename _ (η _) * _-∑ j : Fin r,rename _ (η _) * ∑ s : Fin r,rename _ (η _) * _=_
  simp_rw [det,adj,entry]
  rfl

theorem compatibilityEquations_iff (P : Pencil k N) (I : Fin r ↪ Fin N) (F : Poly k (N+2))
    (a : Vec k 2) (h : Vec k (N+2)) (v : Vec k N) (t : Vec k 2) (e : k) (ns : a 0+a 1≠0)
    (rk : (P.matrix t).rank=r) (nd : ((P.matrix t).submatrix I I).det≠0) :
    let σ := a 0+a 1
    let ν := v+pairScale a • front (n:=2) (gradientAt F h)
    (∀ i, eval (Fin.append (normalParameter a h v) (Fin.append t ![σ⁻¹,e])) (principalCompatibilityForm P I F i)=0) ↔
      σ • (fun j ↦ eval t (P.b j))+ν∈(P.matrix t).mulVecLin.range := by
  intro σ ν
  let A := P.matrix t
  let B := A.submatrix I I
  let y := (fun j ↦ eval t (P.b j))+σ⁻¹ • ν
  have same : σ • y=σ • (fun j ↦ eval t (P.b j))+ν := by
    rw [show y=_ from rfl,smul_add,smul_smul,mul_inv_cancel₀ ns,one_smul]
  have equivalent : y∈A.mulVecLin.range ↔ (A.submatrix I I).det • y=(A.submatrix id I) *ᵥ ((A.submatrix I I).adjugate *ᵥ (y ∘ I)) := principalCompatibility A I rk nd y
  rw [←same,Submodule.smul_mem_iff _ ns,equivalent]
  have value (i) : eval (Fin.append (normalParameter a h v) (Fin.append t ![σ⁻¹,e])) (principalCompatibilityForm P I F i)=
      B.det*y i-((A.submatrix id I) *ᵥ (B.adjugate *ᵥ (y ∘ I))) i := principalCompatibilityForm_eval P I F a h v t e i
  simp only [value,sub_eq_zero]
  constructor
  · intro all;exact funext all
  · exact fun eq i ↦ congrFun eq i

end DimensionGrowth.MovingRadical
