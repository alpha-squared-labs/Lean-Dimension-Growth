/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreCentreFibres
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilRadicalSpan
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryOutputLine
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.NonzeroCentreLevels

/-! The determinant pencil forced by a three-dimensional trilinear
endpoint fibre and its two possible rulings. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

def binarySegre (P Y : Vec k 2) : Vec k 4 := ![P 0*Y 0,P 0*Y 1,P 1*Y 0,P 1*Y 1]

def segreOutputDet (v : Vec k 4) : k := v 0*v 3-v 1*v 2

theorem binarySegre_blocks (p : Vec k (2+2)) :
    binarySegre (front (n:=2) p) (back (m:=2) p)=segreFourValues p := rfl

private theorem binary_multiple {p q : Vec k 2} (np : p≠0) (eq : p 0*q 1-p 1*q 0=0) :
    ∃ c : k,q=c • p := by
  by_cases nq : q=0
  · exact ⟨0,nq.trans (zero_smul k p).symm⟩
  obtain ⟨c,_,hc⟩ := Pencil.binaryProportional np nq eq
  exact ⟨c,hc⟩

theorem segreOutputDet_factor {v : Vec k 4} (det : segreOutputDet v=0) :
    ∃ P Y : Vec k 2,v=binarySegre P Y := by
  let x : Vec k 2 := ![v 0,v 1]
  let y : Vec k 2 := ![v 2,v 3]
  by_cases nx : x=0
  · have e₀ : v 0=0 := congrFun nx 0
    have e₁ : v 1=0 := congrFun nx 1
    refine ⟨![0,1],y,?_⟩
    funext i
    fin_cases i <;> simp [binarySegre,y,e₀,e₁]
  · obtain ⟨c,eq⟩ := binary_multiple (q:=y) nx det
    have e₀ : v 2=c*v 0 := congrFun eq 0
    have e₁ : v 3=c*v 1 := congrFun eq 1
    refine ⟨![1,c],x,?_⟩
    funext i
    fin_cases i <;> simp [binarySegre,x,e₀,e₁]

/-- An affine pencil through a nonzero binary tensor, all of whose
matrices have determinant zero, lies in one of its two rulings. -/
theorem segreOutputDet_ruling (P Y : Vec k 2) (np : P≠0) (ny : Y≠0) (v : Vec k 4)
    (first : segreOutputDet v=0) (next : segreOutputDet (v+binarySegre P Y)=0) :
    (∃ V : Vec k 2,v=binarySegre P V) ∨ (∃ X : Vec k 2,v=binarySegre X Y) := by
  obtain ⟨X,V,hv⟩ := segreOutputDet_factor first
  rw [hv] at next ⊢
  have eq : (P 0*X 1-P 1*X 0)*(Y 0*V 1-Y 1*V 0)=0 := by
    calc
      _=segreOutputDet (binarySegre X V+binarySegre P Y) := by simp [segreOutputDet,binarySegre]; ring
      _=0 := next
  rcases mul_eq_zero.mp eq with h|h
  · obtain ⟨c,hc⟩ := binary_multiple np h
    subst X
    left
    refine ⟨c • V,funext fun i ↦ ?_⟩
    fin_cases i <;> simp [binarySegre] <;> ring
  · obtain ⟨c,hc⟩ := binary_multiple ny h
    subst V
    right
    refine ⟨c • X,funext fun i ↦ ?_⟩
    fin_cases i <;> simp [binarySegre] <;> ring

/-- A three-dimensional nonzero-centre fibre forces the entire pencil
of the original frequency and displacement output into the determinant cone. -/
theorem trilinear_largeCentre_pencil [IsAlgClosed k] (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) (p v : Vec k 4)
    (dim : 3≤affineDim (nonzeroCentreEndpointFiber M p v)) (u a : k) :
    segreOutputDet (u • v+a • M.mapValue p)=0 := by
  let D : Poly k 4 := X 0*X 3-X 1*X 2
  have ev (y : Vec k 4) : eval y D=segreOutputDet y := by simp [D,segreOutputDet]
  have onImage (x) : eval (M.mapValue x) D=0 := by rw [ev,tensor]; simp [segreOutputDet,segreFourValues]; ring
  have van (y) (hy : y∈exceptionalOutputCone M) : eval y D=0 := by
    apply hy D
    rintro w (hw|⟨⟨x,hx⟩,_⟩)
    · simp [hw,D]
    · exact (show M.mapValue x=w from hx) ▸ onImage x
  have fib (y : Vec k 4) (ny : y≠0) : affineDim (M.fiber y)≤1 :=
    affineDim_le_of_dimAtMost (d:=1) (dimAtMost_subset (fun x hx ↦ (tensor x).symm.trans hx)
      (segreFour_nonzeroFibre_dimension y ny))
  obtain ⟨b,r,sum,prod⟩ := prescribedCentreScalars u a
  have centre : centreOutput v (M.mapValue p) ![b,r]=u • v+a • M.mapValue p := by
    simp only [centreOutput,Matrix.cons_val_zero,Matrix.cons_val_one,neg_add_rev,←neg_smul,sum,prod,add_comm]
  let G := aeval (centreOutputPolys v (M.mapValue p)) D
  have zero : G=0 := by
    by_contra nz
    have cap := centre_small_of_separator M fib p v D van nz
    exact (by decide : ¬(3:WithBot ℕ∞)≤2) (dim.trans (affineDim_le_of_dimAtMost (d:=2) cap))
  rw [←centre,←ev]
  have value : eval ![b,r] G=eval (centreOutput v (M.mapValue p) ![b,r]) D := by
    change aeval (R:=k) ![b,r] (aeval _ D)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    exact congrArg (fun z : Vec k 4 ↦ eval z D) (funext fun i ↦ centreOutput_eval _ _ i _)
  rw [←value,zero,map_zero]

/-- The same pencil condition holds on the full fibre. When a zero
centre occurs, the two generators are already proportional. -/
theorem trilinear_threeDimensional_pencil [IsAlgClosed k] (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) (p v : Vec k 4)
    (dim : 3≤affineDim (twoEndpointFiber M p v)) (u a : k) :
    segreOutputDet (u • v+a • M.mapValue p)=0 := by
  rcases (zeroCentreEndpointFiber M p v).eq_empty_or_nonempty with empty|⟨z,hz⟩
  · rw [twoEndpointFiber_splitCentre,empty,Set.union_empty] at dim
    exact trilinear_largeCentre_pencil M tensor p v dim u a
  · rw [zeroCentre_proportional M p v hz,smul_smul,←add_smul,tensor]
    simp [segreOutputDet,segreFourValues]
    ring

end DimensionGrowth
