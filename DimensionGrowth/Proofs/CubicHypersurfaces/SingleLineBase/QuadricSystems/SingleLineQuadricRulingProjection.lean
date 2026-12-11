/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineSurfaceRemaining
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineOrdinaryRulingSpan
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicMatrixGraph
import Mathlib.Algebra.MvPolynomial.Funext
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreCentrePencil

/-! Project the actual four outputs of the quadric image onto the binary
square. On an ordinary ruling the projection forces the *original*
normal endpoint to have the displacement's binary direction. -/
@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth.SingleLineOrdinaryRuling
variable {k : Type} [Field k]

def binarySquare (x : Vec k 2) : Vec k 3 := ![(x 0)^2,x 0*x 1,(x 1)^2]

theorem binarySquare_eq_zero {x : Vec k 2} : binarySquare x=0 ↔ x=0 := by
  constructor
  · intro z
    have h₀ : (x 0)^2=0 := congrFun z 0
    have h₁ : (x 1)^2=0 := congrFun z 2
    funext i
    fin_cases i <;> simp_all
  · rintro rfl
    funext i
    fin_cases i <;> simp [binarySquare]

structure SquareProjection (M : NormalForms k 4 4) where
  P : Vec k 4 →ₗ[k] Vec k 2
  R : Vec k 4 →ₗ[k] Vec k 3
  ontoP : Function.Surjective P
  ontoR : Function.Surjective R
  read : ∀ x,R (M.mapValue x)=binarySquare (P x)
  base : ∀ x∈P.ker,M.mapValue x=0

/-- The existing single-line and square-output conditions give both
linear quotient maps and their actual common base plane. -/
theorem squareProjection_exists [Infinite k] (M : NormalForms k 4 4)
    (line : singleLine M.base) (square : M.hasBinarySquareOutputs) : Nonempty (SquareProjection M) := by
  obtain ⟨c,s,a,b,ci,ns,ha,hb,q0,q1,q2⟩ := square
  simp only [Function.comp_apply] at q0 q1 q2
  let H := Fintype.linearCombination k M.outputs ∘ c
  have ind : LinearIndependent k H := ci.map' _ (LinearMap.ker_eq_bot.mpr M.independent.fintypeLinearCombination_injective)
  let P : Vec k 4 →ₗ[k] Vec k 2 := LinearMap.pi ![linearFormEvaluation ha,linearFormEvaluation hb]
  let R : Vec k 4 →ₗ[k] Vec k 3 := s⁻¹ • Matrix.mulVecLin c
  have split (t : Vec k 4) : P t=![eval t a,eval t b] := by funext i;fin_cases i <;> rfl
  have read (x : Vec k 4) : R (M.mapValue x)=binarySquare (P x) := by
    have ev (i : Fin 3) : c i ⬝ᵥ M.mapValue x=eval x (Fintype.linearCombination k M.outputs (c i)) := by
      simp [NormalForms.mapValue,Fintype.linearCombination_apply,dotProduct,smul_eq_C_mul]
    funext i
    change s⁻¹*(c i ⬝ᵥ M.mapValue x)=_
    rw [ev,split]
    fin_cases i <;> simp [binarySquare,q0,q1,q2,ns,mul_assoc]
  have pSur : Function.Surjective P := by
    by_contra bad
    obtain ⟨f,nf,kill⟩ := P.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (fun ht ↦ bad (LinearMap.range_eq_top.mp ht)))
    let w₀ := f (Pi.single 0 1)
    let w₁ := f (Pi.single 1 1)
    have fval (v : Vec k 2) : f v=v 0*w₀+v 1*w₁ := by
      have vde : v=v 0 • Pi.single 0 1+v 1 • Pi.single 1 1 := by funext j;fin_cases j <;> simp
      calc f v = f (v 0 • Pi.single 0 1+v 1 • Pi.single 1 1) := congrArg f vde
           _ = _ := by simp only [map_add,map_smul,smul_eq_mul,w₀,w₁]
    have rel : Fintype.linearCombination k H ![w₀,w₁,0]=0 := by
      apply MvPolynomial.funext
      intro t
      have z : f (P t)=0 := kill (LinearMap.mem_range_self P t)
      rw [fval,split] at z
      change eval t (∑ i,(![w₀,w₁,0] i) • H i)=_
      simp [Fin.sum_univ_three,H,q0,q1,q2,smul_eq_C_mul]
      change eval t a*w₀+eval t b*w₁=0 at z
      linear_combination s*eval t a*z
    have zero : (![w₀,w₁,0] : Vec k 3)=0 := ind.fintypeLinearCombination_injective (rel.trans (map_zero _).symm)
    apply nf
    apply LinearMap.ext
    intro v
    rw [fval,show w₀=0 from congrFun zero 0,show w₁=0 from congrFun zero 1,mul_zero,mul_zero,add_zero]
    rfl
  have rSur : Function.Surjective R := by
    intro x
    obtain ⟨y,hy⟩ := ci.mulVec_surjective (s • x)
    exact ⟨y,show s⁻¹ • (c *ᵥ y)=x by rw [hy,inv_smul_smul₀ ns]⟩
  obtain ⟨U,two,base⟩ := normalForms_singleLine_zeroFiber M line
  have ker := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr pSur,finrank_top,finrank_fin_fun,finrank_fin_fun] at ker
  have inc : U≤P.ker := by
    intro x hx
    apply binarySquare_eq_zero.mp
    rw [←read,show M.mapValue x=0 from (Set.ext_iff.mp base x).mpr hx,map_zero]
  have equal := Submodule.eq_of_le_of_finrank_eq inc (show finrank k U=finrank k P.ker by omega)
  exact ⟨⟨P,R,pSur,rSur,read,fun x hx ↦ (Set.ext_iff.mp base x).mpr (equal ▸ hx)⟩⟩

namespace SquareProjection
variable {M : NormalForms k 4 4} (B : SquareProjection M)

/-- The determinant square of the actual two-endpoint equation forces
the two binary directions to coincide. No condition on the centre is needed. -/
theorem endpoint_direction {p v : Vec k 4} (np : B.P p≠0) {μ : k}
    (freq : B.R v=μ • B.R (M.mapValue p)) {z : Vec k (4+2)} (hz : z∈twoEndpointFiber M p v) :
    ∃ l : k,B.P (front (n:=2) z)=l • B.P p := by
  let P := B.P p
  let X := B.P (front (n:=2) z)
  let b := back (m:=4) z 0
  let r := back (m:=4) z 1
  have sum : b+r≠0 := right_ne_zero_of_mul hz.1
  have eq := congrArg B.R hz.2.2.2
  simp only [map_add,map_smul,map_neg,freq,B.read] at eq
  change b • binarySquare X+r • binarySquare (X+P)= -(μ • binarySquare P) at eq
  have e₀ := congrFun eq 0
  have e₁ := congrFun eq 1
  have e₂ := congrFun eq 2
  dsimp [binarySquare] at e₀ e₁ e₂
  have det : (b+r)*(P 0*X 1-P 1*X 0)^2=0 := by
    linear_combination (P 1)^2*e₀ - 2*(P 0)*(P 1)*e₁ + (P 0)^2*e₂
  exact binary_multiple np ((pow_eq_zero_iff (by decide : 2≠0)).mp ((mul_eq_zero.mp det).resolve_left sum))

end SquareProjection
end DimensionGrowth.SingleLineOrdinaryRuling
