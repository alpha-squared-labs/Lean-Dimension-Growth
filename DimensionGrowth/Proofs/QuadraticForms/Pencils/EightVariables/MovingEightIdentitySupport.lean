/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightPairCentre
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! The joint shift-frequency conditions of the free-U regular branch of the moving-pencil count
in eight effective variables. Scaling both binary shift coordinates by the nonzero scalar shift
parametrizes the two additional flat-phase equations polynomially. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth.MovingEightPair
variable {k : Type} [Field k]

def identityLinear (P : Pencil k 2) (h : Vec k 8) : Vec k 2 :=
  ![h 5*h 0+quad P.M₀ ![h 6,h 7],h 5*h 1+quad P.M₁ ![h 6,h 7]]

def identityFreeLocus (k : Type) [Field k] : Set (Vec k 16) :=
  {z | z 3=0 ∧ z 4=0 ∧ z 8=0 ∧ z 9=0}

def identityFlatLocus (P : Pencil k 2) : Set (Vec k 16) :=
  {z ∈ identityFreeLocus k | z 5≠0 ∧ identityLinear P (front (n:=8) z)=0}

private theorem image_dimension [Infinite k] {n : ℕ} (S : Set (Vec k 16)) (F : Fin 16 → Poly k n)
    (cover : ∀ z ∈ S, ∃ a, (fun i ↦ eval a (F i))=z) : affineDim S ≤ n := by
  let U := (Set.univ : Set (Vec k n))
  have sub : S ⊆ parametrizedImage (a:=0) U F := by
    intro z hz
    obtain ⟨a,eq⟩ := cover z hz
    have full : Fin.append a (0 : Vec k 0) = a := funext (Fin.append_left a 0)
    exact ⟨a,Set.mem_univ _,0,by simpa only [full] using eq⟩
  exact (affineDim_mono sub).trans ((parametrizedImage_dimension (a:=0) U F).trans_eq
    (by simp [U,affineDim_univ]))

/-- The free scalar branch costs four independent original coordinates. -/
theorem identityFreeLocus_codim [Infinite k] : codimAtLeast (identityFreeLocus k) 4 := by
  let f : Fin 16 → Poly k 12 := ![X 0,X 1,X 2,0,0,X 3,X 4,X 5,0,0,X 6,X 7,X 8,X 9,X 10,X 11]
  refine Or.inr ⟨by decide,image_dimension _ f ?_⟩
  rintro z ⟨p,r,v,w⟩
  let a : Vec k 12 := ![z 0,z 1,z 2,z 5,z 6,z 7,z 10,z 11,z 12,z 13,z 14,z 15]
  refine ⟨a,?_⟩
  funext i
  fin_cases i <;> simp [f,a,p,r,v,w]

/-- The two coefficients of the vanishing ratio phase determine the two
free coefficient displacements since the ξ-displacement is nonzero. -/
theorem identityFlatLocus_codim [Infinite k] (P : Pencil k 2) : codimAtLeast (identityFlatLocus P) 6 := by
  let Q (M : Mat k 2) : Poly k 10 :=
    X 2*(C (M 0 0)*X 2+C (M 0 1)*X 3)+X 3*(C (M 1 0)*X 2+C (M 1 1)*X 3)
  let f : Fin 16 → Poly k 10 := ![-X 1*Q P.M₀,-X 1*Q P.M₁,X 0,0,0,X 1,X 1*X 2,X 1*X 3,
    0,0,X 4,X 5,X 6,X 7,X 8,X 9]
  refine Or.inr ⟨by decide,image_dimension _ f ?_⟩
  rintro z ⟨⟨p,r,v,w⟩,nw,flat⟩
  let a : Vec k 10 := ![z 2,z 5,z 6/z 5,z 7/z 5,z 10,z 11,z 12,z 13,z 14,z 15]
  have scale (M : Mat k 2) : (z 5)^2 * eval a (Q M) = quad M ![z 6,z 7] := by
    simp [Q,a,quad,dot,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    field_simp
  have first (M : Mat k 2) (c : k) (eqn : z 5*c+quad M ![z 6,z 7]=0) :
      eval a (-X 1*Q M)=c := by
    simp only [map_mul,map_neg,eval_X,show a 1=z 5 from rfl]
    apply mul_left_cancel₀ nw
    linear_combination -scale M-eqn
  have c₀ := first _ _ (show z 5*z 0+quad P.M₀ ![z 6,z 7]=0 from congrFun flat 0)
  have c₁ := first _ _ (show z 5*z 1+quad P.M₁ ![z 6,z 7]=0 from congrFun flat 1)
  refine ⟨a,?_⟩
  funext i
  fin_cases i <;> first | exact c₀ | exact c₁ | simp [f,a,p,r,v,w,field]

end DimensionGrowth.MovingEightPair
