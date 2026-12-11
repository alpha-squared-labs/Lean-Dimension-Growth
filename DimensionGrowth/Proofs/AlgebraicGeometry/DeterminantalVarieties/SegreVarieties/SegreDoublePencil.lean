/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitDiscriminant
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicMatrixGraph
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The two normalized residual quadrics and the split discriminant
give a three-by-three linear determinant on the original two-axis
pencil. All linear corrections to the boundary forms are retained. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

private theorem segreQuadraticCorrection {n : ℕ} {L A V : Poly k n} (lin : L.IsHomogeneous 1) (nz : L≠0)
    (qa : A.IsHomogeneous 2) (qv : V.IsHomogeneous 2) (same : ∀ x,eval x L=0 → eval x A=eval x V) :
    ∃ h : Poly k n,h.IsHomogeneous 1 ∧ A=V+L*h := by
  obtain ⟨a,la⟩ := homogeneous_one lin
  have na : a≠0 := fun z ↦ nz (by simp [la,z,linForm])
  have vL (x) : eval x L=a ⬝ᵥ x := by simp [la,linForm,dotProduct]
  obtain ⟨g,eq⟩ := linForm_dvd_of_vanish a na (A-V) fun x hx ↦ by
    rw [map_sub,same x ((vL x).trans hx),sub_self]
  rw [←la] at eq
  have project := congrArg (homogeneousComponent 2) (eq.trans (mul_comm ..))
  rw [homogeneousComponent_eq_self (qa.sub qv),component_mul_form lin] at project
  let h := homogeneousComponent 1 g
  have out : A-V=h*L := by simpa only [ite_eq_left (by decide : 1≤2),Nat.reduceSub,h] using project
  exact ⟨h,homogeneousComponent_mem 1 g,by linear_combination out⟩

/-- The restored cubic determinant, allowing both extra coordinates to
be arbitrary linear forms and the six auxiliary coordinates to come
from a rectangular map on the original space. -/
theorem segreThreefold_pencilDeterminant {n : ℕ} (M : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k)
    {L A B C₀ : Poly k 6} (lin : L.IsHomogeneous 1) (nz : L≠0) (qa : A.IsHomogeneous 2) (qb : B.IsHomogeneous 2)
    (lead : ∀ x,eval x L=M x 0 0) (quartic : (L*C₀-B*A).IsHomogeneous 4)
    (sing : ∀ (s t : k) (z : Vec k 3),M.symm (of ![s • z,t • z])∈singularCone (L*C₀-B*A))
    (l m : Dual k (Vec k 3)) (c : k)
    (row : ∀ x : Vec k 6,M x 0 0=0 → eval x A=l (M x 0)*m (M x 0))
    (col : ∀ x : Vec k 6,M x 0 0=0 → eval x B=c*(M x 1 0)^2)
    (π : Vec k n →ₗ[k] Vec k 6) (u v : Dual k (Vec k n)) :
    ∃ T : Vec k n →ₗ[k] Mat k 3,∀ z,
      u z*(v z*eval (π z) L+eval (π z) A)+v z*eval (π z) B+eval (π z) C₀=(T z).det := by
  let s := segreRowPolynomial M 1 (LinearMap.proj 0)
  let p := segreRowPolynomial M 0 l
  let q := segreRowPolynomial M 0 m
  let r := segreRowPolynomial M 1 l
  let t := segreRowPolynomial M 1 m
  have sv (x) : eval x s=M x 1 0 := segreRowPolynomial_eval M 1 _ x
  have hD := segreQuartic_sectionFormula M quartic sing lead l m c fun x hx ↦ by
    simp only [map_sub,map_mul,lead,hx,zero_mul,zero_sub,col x hx,row x hx]
    ring
  change L*C₀-B*A= -C c*(s*p-L*r)*(s*q-L*t) at hD
  obtain ⟨a,ha,sa⟩ := segreQuadraticCorrection (L:=L) (A:=A) (V:=p*q) lin nz qa
    ((segreRowPolynomial_hom M 0 l).mul (segreRowPolynomial_hom M 0 m)) fun x hx ↦ by
      rw [map_mul,segreRowPolynomial_eval,segreRowPolynomial_eval]
      exact row x ((lead x).symm.trans hx)
  obtain ⟨b,hb,sb⟩ := segreQuadraticCorrection (L:=L) (A:=B) (V:=C c*(s*s)) lin nz qb
    (((segreRowPolynomial_hom M 1 (LinearMap.proj 0)).mul
      (segreRowPolynomial_hom M 1 (LinearMap.proj 0))).C_mul c) fun x hx ↦ by
      rw [map_mul,map_mul,eval_C,sv,←pow_two]
      exact col x ((lead x).symm.trans hx)
  have sc : C₀=C c*(s*(p*t+q*r)-L*r*t)+b*(p*q)+a*(C c*(s*s))+L*a*b := by
    apply mul_left_cancel₀ nz
    rw [sa,sb] at hD
    linear_combination hD
  let U (f : Poly k 6) (hf : f.IsHomogeneous 1) := (linearFormEvaluation hf).comp π
  let ss := U s (segreRowPolynomial_hom ..)
  let pp := U p (segreRowPolynomial_hom ..)
  let qq := U q (segreRowPolynomial_hom ..)
  let rr := U r (segreRowPolynomial_hom ..)
  let tt := U t (segreRowPolynomial_hom ..)
  let entries : Mat (Dual k (Vec k n)) 3 := !![U L lin,ss,pp;(-c) • ss,u+U b hb,(-c) • rr;-qq,-tt,v+U a ha]
  let T : Vec k n →ₗ[k] Mat k 3 := LinearMap.pi fun i ↦ LinearMap.pi fun j ↦ entries i j
  refine ⟨T,fun z ↦ ?_⟩
  let e := eval (π z)
  have eq : T z=!![e L,e s,e p;-c*e s,u z+e b,-c*e r;-e q,-e t,v z+e a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [eq,det_fin_three,sa,sb,sc]
  simp [e]
  ring

end DimensionGrowth
