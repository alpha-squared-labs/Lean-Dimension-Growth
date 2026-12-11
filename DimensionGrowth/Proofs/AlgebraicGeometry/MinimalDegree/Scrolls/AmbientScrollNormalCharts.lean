/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollCharts
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollReducedCovers
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.Data.Fin.Embedding

/-! The split rank-four and symmetric rank-three parametrizations of
the projected quadric, with all original free coordinates retained.
The standard third-column ideals are tested on two explicit charts. -/

public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {m n p : ℕ}

private def inFrame (L : Vec k m →ₗ[k] Vec k n) (P : Fin m → Poly k p) (i : Fin n) : Poly k p :=
  aeval P (functionalPolynomial ((LinearMap.proj i).comp L))

private theorem inFrame_value (L : Vec k m →ₗ[k] Vec k n) (P : Fin m → Poly k p) (y : Vec k p) :
    scrollParameterValue (inFrame L P) y=L (scrollParameterValue P y) := by
  funext i
  exact (scrollParameter_eval P _ y).trans (eval_functionalPolynomial _ _)

private def segreInput (k : Type) [Field k] (m : ℕ) : Fin (m+4) → Poly k (m+4) :=
  let z (i : Fin 4) : Poly k (m+4) := X (i.natAdd m)
  Fin.append (fun i : Fin m ↦ X (i.castAdd 4)) ![z 0*z 2,z 0*z 3,z 1*z 2,z 1*z 3]

private def conicInput (k : Type) [Field k] (m : ℕ) : Fin (m+3) → Poly k (m+2) :=
  let z (i : Fin 2) : Poly k (m+2) := X (i.natAdd m)
  Fin.append (fun i : Fin m ↦ X (i.castAdd 2)) ![z 0*z 0,z 0*z 1,z 1*z 1]

private theorem segreInput_value (r : Vec k m) (u v w z : k) :
    scrollParameterValue (segreInput k m) (Fin.append r ![u,v,w,z])=Fin.append r ![u*w,u*z,v*w,v*z] := by
  funext i
  cases i using Fin.addCases with
  | left j => simp [scrollParameterValue,segreInput,Fin.append_left]
  | right j => fin_cases j <;> simp [scrollParameterValue,segreInput,Fin.append_right,-Fin.natAdd_eq_addNat]

private theorem conicInput_value (r : Vec k m) (u v : k) :
    scrollParameterValue (conicInput k m) (Fin.append r ![u,v])=Fin.append r ![u*u,u*v,v*v] := by
  funext i
  cases i using Fin.addCases with
  | left j => simp [scrollParameterValue,conicInput,Fin.append_left]
  | right j => fin_cases j <;> simp [scrollParameterValue,conicInput,Fin.append_right,-Fin.natAdd_eq_addNat]

namespace ScrollMatrixBlock

/-- Two scrolls on opposite rulings in a rank-four block and the
two local divisor identities on the charts `us≠0` and `vt≠0`. -/
def segreScrollCharts (T : ScrollMatrixBlock k n) (F : Poly k n) : Prop :=
  ∃ (m : ℕ) (L : Vec k (m+4) ≃ₗ[k] Vec k n),
    (∀ (r : Vec k m) (a b c d : k), let x := L (Fin.append r ![a,b,c,d])
      T.a x=a ∧ T.b x=b ∧ T.c x=c ∧ T.d x=d) ∧
    let P := inFrame L.toLinearMap (segreInput k m)
    let z (i : Fin 4) : Poly k (m+4) := X (i.natAdd m)
    T.chartIdentities F P (z 0) (z 1) (z 2) (z 3) (z 0*z 2) (z 1*z 3)

/-- Two scrolls in the symmetric block on the charts `u≠0` and
`v≠0` of the conic double cover. -/
def conicScrollCharts (T : ScrollMatrixBlock k n) (F : Poly k n) : Prop :=
  ∃ (m : ℕ) (L : Vec k (m+3) ≃ₗ[k] Vec k n),
    (∀ (r : Vec k m) (a b d : k), let x := L (Fin.append r ![a,b,d])
      T.a x=a ∧ T.b x=b ∧ T.c x=b ∧ T.d x=d) ∧
    let P := inFrame L.toLinearMap (conicInput k m)
    let z (i : Fin 2) : Poly k (m+2) := X (i.natAdd m)
    T.chartIdentities F P (z 0) (z 1) (z 0) (z 1) (z 0) (z 1)

omit [Field k] in
private theorem splitFourVector (x : Vec k (m+4)) :
    ∃ (r : Vec k m) (a b c d : k), x=Fin.append r ![a,b,c,d] := by
  let z (i : Fin 4) := x (i.natAdd m)
  refine ⟨fun i ↦ x (i.castAdd 4),z 0,z 1,z 2,z 3,funext fun i ↦ ?_⟩
  cases i using Fin.addCases with
  | left j => rw [Fin.append_left]
  | right j => rw [Fin.append_right]; fin_cases j <;> rfl

omit [Field k] in
private theorem splitThreeVector (x : Vec k (m+3)) :
    ∃ (r : Vec k m) (a b d : k), x=Fin.append r ![a,b,d] := by
  let z (i : Fin 3) := x (i.natAdd m)
  refine ⟨fun i ↦ x (i.castAdd 3),z 0,z 1,z 2,funext fun i ↦ ?_⟩
  cases i using Fin.addCases with
  | left j => rw [Fin.append_left]
  | right j => rw [Fin.append_right]; fin_cases j <;> rfl

/-- In rank four each point of the quadric lifts to the Segre
parameters, with its own radical coordinates, hence the two local
scroll equations supply a genuine global ternary matrix. -/
theorem determinantWithMinor_of_segreScrollCharts [IsAlgClosed k] (T : ScrollMatrixBlock k n) {F : Poly k n}
    (cubic : F.IsHomogeneous 3) (irr : Irreducible T.quadric) (data : T.segreScrollCharts F) :
    determinantWithMinor T.quadric F := by
  obtain ⟨m,L,coordinates,charts⟩ := data
  let P := inFrame L.toLinearMap (segreInput k m)
  let z (i : Fin 4) : Poly k (m+4) := X (i.natAdd m)
  apply T.determinantWithMinor_of_scrollCharts cubic irr P (z 0) (z 1) (z 2) (z 3) _ _ _ _
    (segreScroll_masks (Fin.natAddEmb m)) charts
  · intro x zero
    obtain ⟨y,rfl⟩ := L.surjective x
    obtain ⟨r,a,b,c,d,rfl⟩ := splitFourVector y
    obtain ⟨ha,hb,hc,hd⟩ := coordinates r a b c d
    simp only [quadric,map_sub,map_mul,eval_functionalPolynomial,ha,hb,hc,hd] at zero
    obtain ⟨u,v,w,t,rfl,rfl,rfl,rfl⟩ := segreBlock_parameters _ _ _ _ zero
    exact ⟨Fin.append r ![u,v,w,t],(inFrame_value ..).trans (congrArg L (segreInput_value r u v w t))⟩
  · intro y
    obtain ⟨r,u,v,w,t,rfl⟩ := splitFourVector y
    simp only [P,inFrame_value,segreInput_value,LinearEquiv.coe_toLinearMap,z,eval_X,Fin.append_right]
    exact coordinates r _ _ _ _

theorem determinant_of_segreScrollCharts [IsAlgClosed k] (T : ScrollMatrixBlock k n) {F : Poly k n}
    (cubic : F.IsHomogeneous 3) (irr : Irreducible T.quadric) (data : T.segreScrollCharts F) :
    ∃ J : Vec k n →ₗ[k] Mat k 3, ∀ x, eval x F=(J x).det :=
  (T.determinantWithMinor_of_segreScrollCharts cubic irr data).forget

/-- In rank three the double cover also reaches the zero block.
Local equality of the pulled-back divisors allows either one to
split upstairs. -/
theorem determinantWithMinor_of_conicScrollCharts [IsAlgClosed k] (T : ScrollMatrixBlock k n) {F : Poly k n}
    (cubic : F.IsHomogeneous 3) (irr : Irreducible T.quadric) (data : T.conicScrollCharts F) :
    determinantWithMinor T.quadric F := by
  obtain ⟨m,L,coordinates,charts⟩ := data
  let P := inFrame L.toLinearMap (conicInput k m)
  let z (i : Fin 2) : Poly k (m+2) := X (i.natAdd m)
  have distinct : (0:Fin 2).natAdd m≠(1:Fin 2).natAdd m := (Fin.natAdd_injective 2 m).ne (by decide)
  apply T.determinantWithMinor_of_scrollCharts cubic irr P (z 0) (z 1) (z 0) (z 1) _ _ _ _ (conicScroll_masks distinct) charts
  · intro x zero
    obtain ⟨y,rfl⟩ := L.surjective x
    obtain ⟨r,a,b,d,rfl⟩ := splitThreeVector y
    obtain ⟨ha,hb,hc,hd⟩ := coordinates r a b d
    simp only [quadric,map_sub,map_mul,eval_functionalPolynomial,ha,hb,hc,hd] at zero
    obtain ⟨u,v,rfl,rfl,rfl⟩ := conicBlock_parameters _ _ _ zero
    exact ⟨Fin.append r ![u,v],(inFrame_value ..).trans (congrArg L (conicInput_value r u v))⟩
  · intro y
    let r (i : Fin m) := y (i.castAdd 2)
    let u := y ((0 : Fin 2).natAdd m)
    let v := y ((1 : Fin 2).natAdd m)
    have split : y=Fin.append r ![u,v] := by
      funext i
      cases i using Fin.addCases with
      | left j => rw [Fin.append_left]
      | right j => rw [Fin.append_right];fin_cases j <;> rfl
    rw [split]
    simp only [P,inFrame_value,conicInput_value,LinearEquiv.coe_toLinearMap,z,eval_X,Fin.append_right]
    have values := coordinates r (u*u) (u*v) (v*v)
    exact ⟨values.1,values.2.1,values.2.2.1.trans (mul_comm u v),values.2.2.2⟩

theorem determinant_of_conicScrollCharts [IsAlgClosed k] (T : ScrollMatrixBlock k n) {F : Poly k n}
    (cubic : F.IsHomogeneous 3) (irr : Irreducible T.quadric) (data : T.conicScrollCharts F) :
    ∃ J : Vec k n →ₗ[k] Mat k 3, ∀ x, eval x F=(J x).det :=
  (T.determinantWithMinor_of_conicScrollCharts cubic irr data).forget

end ScrollMatrixBlock
end DimensionGrowth
