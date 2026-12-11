/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightIdentitySupport
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRegularSplit

/-! Uniform equation complexity and passage from the residue-field parameters
to the geometric exceptional loci of the regular row. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth.MovingEightPair
variable {k K : Type} [Field k] [Field K]

def extendPencil (ι : k →+* K) (P : Pencil k 2) : Pencil K 2 where
  M₀ := P.M₀.map ι
  M₁ := P.M₁.map ι
  sym₀ := P.sym₀.map _
  sym₁ := P.sym₁.map _
  b i := MvPolynomial.map ι (P.b i)
  bquad i := (P.bquad i).map _
  C := MvPolynomial.map ι P.C
  cubic := P.cubic.map _

private def flatEquation (i : Fin 16) (M : Mat k 2) : Poly k 16 :=
  X 5*X i + X 6*(C (M 0 0)*X 6+C (M 0 1)*X 7)+X 7*(C (M 1 0)*X 6+C (M 1 1)*X 7)

private theorem flatEquation_hom (i : Fin 16) (M : Mat k 2) : (flatEquation i M).IsHomogeneous 2 := by
  have linear (a b : k) : (C a*X 6+C b*X 7 : Poly k 16).IsHomogeneous 1 :=
    ((isHomogeneous_X k _).C_mul _).add ((isHomogeneous_X k _).C_mul _)
  exact (((isHomogeneous_X k 5).mul (isHomogeneous_X k i)).add ((isHomogeneous_X k 6).mul
    (linear _ _))).add ((isHomogeneous_X k 7).mul (linear _ _))

private theorem flatEquation_value (i : Fin 16) (M : Mat k 2) (z : Vec k 16) :
    eval z (flatEquation i M)=z 5*z i+quad M ![z 6,z 7] := by
  simp [flatEquation,quad,dot,mulVec,dotProduct,Fin.sum_univ_two]; ring

theorem identityFreeLocus_complexity : complexity (identityFreeLocus k) 24 := by
  let A : Chart k 16 := ⟨[X 3,X 4,X 8,X 9],[]⟩
  have bound : A.bounded 7 := by
    simp [A,Chart.bounded,List.mem_cons]
  simpa [A,Chart.carrier,identityFreeLocus] using Chart.complexity_carrier bound

theorem identityFlatLocus_complexity (P : Pencil k 2) : complexity (identityFlatLocus P) 24 := by
  let A : Chart k 16 := ⟨[X 3,X 4,X 8,X 9,flatEquation 0 P.M₀,flatEquation 1 P.M₁],[X 5]⟩
  have deg (i) (M : Mat k 2) : (flatEquation i M).totalDegree ≤ 7 := (flatEquation_hom i M).totalDegree_le.trans (by decide)
  have bound : A.bounded 7 := by simp [A,Chart.bounded,List.mem_cons,deg]
  have same : A.carrier=identityFlatLocus P := by
    ext z
    have flat : identityLinear P (front (n:=8) z)=0 ↔
        eval z (flatEquation 0 P.M₀)=0 ∧ eval z (flatEquation 1 P.M₁)=0 := by
      rw [flatEquation_value,flatEquation_value]
      change (![_,_] : Vec k 2) = 0 ↔ _
      exact ⟨fun h ↦ ⟨congrFun h 0,congrFun h 1⟩,fun ⟨x,y⟩ ↦ by funext i; fin_cases i <;> assumption⟩
    simp only [A,Chart.carrier,Set.mem_ofPred_eq,identityFlatLocus,identityFreeLocus,flat]
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,eval_X]
    tauto
  rw [←same]
  exact Chart.complexity_carrier bound

theorem identityFreeLocus_extend (ι : k →+* K) (z : Vec k 16) :
    extendVec ι z ∈ identityFreeLocus K ↔ z ∈ identityFreeLocus k := by
  simp [extendVec,identityFreeLocus]

theorem identityFlatLocus_extend (ι : k →+* K) (P : Pencil k 2) (z : Vec k 16) :
    extendVec ι z ∈ identityFlatLocus (extendPencil ι P) ↔ z ∈ identityFlatLocus P := by
  have dotQ (M : Mat k 2) : quad (M.map ι) ![ι (z 6),ι (z 7)] = ι (quad M ![z 6,z 7]) := by
    simp [quad,dot,mulVec,dotProduct,Fin.sum_univ_two]
  have lin : identityLinear (extendPencil ι P) (front (n:=8) (extendVec ι z)) =
      extendVec ι (identityLinear P (front (n:=8) z)) := by
    funext i
    fin_cases i <;> simp [identityLinear,extendPencil,extendVec,front,dotQ]
  change (_ ∧ _ ∧ identityLinear (extendPencil ι P) _=0) ↔ (_ ∧ _ ∧ identityLinear P _=0)
  rw [identityFreeLocus_extend,lin]
  have inj (x : Vec k 2) : extendVec ι x=0 ↔ x=0 := by simp [funext_iff,extendVec]
  rw [inj]
  simp [extendVec]

end DimensionGrowth.MovingEightPair
