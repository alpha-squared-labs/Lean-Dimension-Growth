/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointBaseRays
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreAxisParameters
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! The four-dimensional zero-centre piece in the count with a base line and isolated points. Its original
normal endpoint is T−ρp, with T on the marked plane; the two multipliers
are σ(1−ρ) and σρ. These are polynomial functions of four parameters. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] {f : ℕ}

/-- The two blocks remain in the order of the original twist variables. -/
def pairCoefficients (M : NormalForms k 4 f) (p : Vec k 4) (z : Vec k (4+2)) : Vec k (f+4) :=
  Fin.append (back (m:=4) z 1 • M.mapValue (front (n:=2) z+p)) (front (n:=2) z)

def planeParameters (A : Vec k 2 →ₗ[k] Vec k 4) (p : Vec k 4) (u : Vec k 2) (s r : k) : Vec k (4+2) :=
  Fin.append (A u-r • p) ![s*(1-r),s*r]

private def planePolynomials (A : Vec k 2 →ₗ[k] Vec k 4) (p : Vec k 4) : Fin (4+2) → Poly k 4 :=
  Fin.append (fun i ↦ C (A.toMatrix' i 0)*X 0+C (A.toMatrix' i 1)*X 1-X 3*C (p i))
    ![X 2*(1-X 3),X 2*X 3]

private theorem planePolynomials_eval (A : Vec k 2 →ₗ[k] Vec k 4) (p : Vec k 4) (u : Vec k 2) (s r : k) :
    (fun i ↦ eval ![u 0,u 1,s,r] (planePolynomials A p i))=planeParameters A p u s r := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    have mat := congrFun (A.toMatrix'_mulVec u) i
    simp [planePolynomials,planeParameters,mulVec,dotProduct,Fin.sum_univ_two,←mat]
  | right i =>
    simp only [planePolynomials,planeParameters,Fin.append_right]
    fin_cases i <;> simp

/-- Any surviving top-dimensional component contains even the boundary
values of the polynomial parametrization. No condition on the other
endpoint deletions is needed. -/
theorem planeParameters_mem_component [Infinite k] (A : Vec k 2 →ₗ[k] Vec k 4) (p : Vec k 4)
    (S C : Set (Vec k (4+2))) (top : topComponent S C 4)
    (centre : ∀ z∈S,let b := back (m:=4) z 0; let r := back (m:=4) z 1
      b+r≠0 ∧ front (n:=2) z+(r/(b+r)) • p∈A.range) :
    ∀ u s r,planeParameters A p u s r∈C := by
  intro u s r
  rw [←planePolynomials_eval]
  apply polynomialParameters_mem_topComponent (planePolynomials A p) S C _ top ![u 0,u 1,s,r]
  intro z hz
  let b := back (m:=4) z 0
  let a := back (m:=4) z 1
  let σ := b+a
  let ρ := a/σ
  obtain ⟨ne,T,eq⟩ := centre z hz
  have ar : σ*ρ=a := by dsimp [ρ];field_simp [show σ≠0 from ne]
  have br : σ*(1-ρ)=b := by rw [mul_sub,mul_one,ar];dsimp [σ];ring
  refine ⟨![T 0,T 1,σ,ρ],(planePolynomials_eval A p T σ ρ).trans ?_⟩
  rw [planeParameters,br,ar,show A T=front (n:=2) z+ρ • p from eq,add_sub_cancel_right]
  have pair : ![b,a]=back (m:=4) (n:=2) z := by funext i;fin_cases i <;> rfl
  rw [pair];exact Fin.append_castAdd_natAdd

/-- On the zero-output plane the original coefficient map reads
(U dH_p(T), T−ρp), with U=σρ(1−ρ). -/
theorem planeCoefficientFormula [NeZero (2:k)] (M : NormalForms k 4 f) (A : Vec k 2 →ₗ[k] Vec k 4)
    (p : Vec k 4) (hp : M.mapValue p=0) (plane : ∀ u,M.mapValue (A u)=0)
    (u : Vec k 2) (s r : k) :
    pairCoefficients M p (planeParameters A p u s r)=
      Fin.append ((s*r*(1-r)) • (jacobian M.outputs p).mulVecLin (A u)) (A u-r • p) := by
  let t := A u-r • p
  have backR : back (m:=4) (planeParameters A p u s r) 1=s*r := Fin.append_right t ![s*(1-r),s*r] 1
  have frontT : front (n:=2) (planeParameters A p u s r)=t := funext (Fin.append_left t _)
  have sum : t+p=A u+(1-r) • p := by dsimp [t];rw [sub_smul,one_smul];abel
  have read : M.mapValue (A u+(1-r) • p)=(1-r) • (jacobian M.outputs p).mulVecLin (A u) := by
    funext i
    change eval _ (M.outputs i)=(1-r)*((jacobian M.outputs p).row i ⬝ᵥ A u)
    rw [quadric_normalIncrement (M.quadratic i),(M.quadratic i).eval_smul,
      show eval (A u) (M.outputs i)=0 from congrFun (plane u) i,
      show eval p (M.outputs i)=0 from congrFun hp i,M.jacobian_quadric_row,mulVec_smul,smul_dotProduct]
    simp
  rw [pairCoefficients,backR,frontT,sum,read,smul_smul]

end DimensionGrowth.LinePoint
