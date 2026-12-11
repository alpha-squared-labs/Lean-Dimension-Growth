/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourRegularCentre
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourRuledFrame
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourRegularCentre
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.NonzeroCentreLevels
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryOutputLine
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreCentrePencil
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank

/-! The nonzero first centre coordinate of the rank-two ruled conic.
The three active coordinates have finite levels, while the fourth
coordinate is free. A threefold forces the whole original output pencil
into the determinant cone. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.PlaneConicFour

variable {K : Type} [Field K]

private theorem squareRoots_finite (c : K) : {x : K | x*x=c}.Finite := by
  let A := {x : K | x*x=c}
  change A.Finite
  rcases A.eq_empty_or_nonempty with empty|⟨y,hy⟩
  · exact empty.symm ▸ Set.finite_empty
  have incl : A⊆{y,-y} := by
    intro x hx
    have value : x*x=c := hx
    have reference : y*y=c := hy
    have test : (x-y)*(x+y)=0 := by linear_combination value-reference
    rcases mul_eq_zero.mp test with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  exact ((Set.finite_singleton (-y)).insert y).subset incl

/-- Off the original marked plane, the three active coordinates are
finite over every output. Only the radical coordinate remains free. -/
theorem ruledOffPlaneLevels [IsAlgClosed K] (M : NormalForms K 4 4) (S R : Vec K 4 ≃ₗ[K] Vec K 4)
    (J : Vec K 3 →ₗ[K] Vec K 4) (mark : ∀ x,(S x) 0=0 ↔ x∈J.range)
    (output : ∀ x,R (M.mapValue x)=ruledValues (S x)) (y : Vec K 4) :
    dimAtMost {x | x∉J.range ∧ M.mapValue x=y} 1 := by
  let Q := (LinearMap.funLeft K K (Fin.castAdd 1 : Fin 3 → Fin (3+1))).comp S.toLinearMap
  have sur : Function.Surjective Q :=
    (LinearMap.funLeft_surjective_of_injective K K _ (Fin.castAdd_injective 3 1)).comp S.surjective
  have rk := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
  have nullity : finrank K Q.ker=1 := by omega
  let h := R y
  let A := {t : Vec K 3 | t 0≠0 ∧ t 0*t 0=h 0 ∧ t 0*t 1=h 1 ∧ t 0*t 2=h 2}
  have inj : Set.InjOn (fun t : Vec K 3 ↦ t 0) A := by
    intro u hu w hw eq
    have eh : u 0=w 0 := eq
    have eq₁ := mul_left_cancel₀ hu.1 (hu.2.2.1.trans (eh ▸ hw.2.2.1).symm)
    have eq₂ := mul_left_cancel₀ hu.1 (hu.2.2.2.trans (eh ▸ hw.2.2.2).symm)
    funext i
    fin_cases i <;> assumption
  have fin : A.Finite := Set.Finite.of_injOn (fun _ hx ↦ hx.2.1) inj (squareRoots_finite (h 0))
  have incl : {x | x∉J.range ∧ M.mapValue x=y}⊆Q ⁻¹' A := by
    intro x hx
    have eq := output x
    rw [hx.2] at eq
    refine ⟨fun h ↦ hx.1 ((mark x).mp h),?_,?_,?_⟩
    · exact (congrFun eq 0).symm
    · exact (congrFun eq 1).symm
    · exact (congrFun eq 2).symm
  apply dimAtMost_subset incl
  apply dimAtMost_of_affineDim_le _ (d:=1)
  rw [affineDim_surjection_preimage Q sur,nullity,Nat.cast_one]
  have bound := add_le_add_right (affineDim_le_of_dimAtMost (d:=0) (dimAtMost_zero_of_finite fin)) (1 : WithBot ℕ∞)
  simpa only [Nat.cast_zero,add_zero,zero_add,add_comm] using bound

/-- If the nonzero-centre part has dimension three, every linear
combination of the output of the displacement and the normal frequency
belongs to the determinant cone in the actual output frame. -/
theorem ruledRegularCentrePencil [IsAlgClosed K] (M : NormalForms K 4 4) (S R : Vec K 4 ≃ₗ[K] Vec K 4)
    (J : Vec K 3 →ₗ[K] Vec K 4) (mark : ∀ x,(S x) 0=0 ↔ x∈J.range)
    (output : ∀ x,R (M.mapValue x)=ruledValues (S x))
    (p v : Vec K 4) (D : Set (Vec K (4+2))) (cx : ∃ b,complexity D b)
    (retained : D⊆twoEndpointFiber M p v)
    (off : ∀ z∈D,(back z 0+back z 1) • front z+back z 1 • p∉J.range) :
    dimAtMost D 3 ∧ (3≤affineDim D → ∀ u a : K,segreOutputDet (u • R v+a • R (M.mapValue p))=0) := by
  let P := linearPullback R.toLinearMap (X (0:Fin 4)*X 3-X 1*X 2)
  let C := {w : Vec K 4 | eval w P=0}
  have evaluate (w : Vec K 4) : eval w P=segreOutputDet (R w) := by
    simp [P,eval_linearPullback,segreOutputDet]
  have onImage (x : Vec K 4) : M.mapValue x∈C := by
    change eval (M.mapValue x) P=0
    rw [evaluate,output x]
    let t := S x
    change (t 0*t 0)*(t 1*t 2)-(t 0*t 1)*(t 0*t 2)=0
    ring
  have levels := ruledOffPlaneLevels M S R J mark output
  have finite (w) (hw : w∉C) : dimAtMost {y | y∉J.range ∧ M.mapValue y=w} 0 :=
    Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hw (hx.2 ▸ onImage x))
  have all : dimAtMost (Set.univ : Set (Vec K 2)) 2 := Or.inr ⟨2,affineDim_univ 2,le_rfl⟩
  refine ⟨incidence_dimension_over_tail (d:=2) (e:=1) D cx _ all (fun _ _ ↦ Set.mem_univ _)
    (fun a ↦ centreSlice M J p v D retained off a (levels _)),?_⟩
  intro large u a
  let G := aeval (centreOutputPolys v (M.mapValue p)) P
  have zero : G=0 := by
    by_contra nz
    have cap := regularCentre_of_separator M J p v D cx retained off C levels finite P (fun _ h ↦ h) nz
    exact (by decide : ¬(3:WithBot ℕ∞)≤2) (large.trans (affineDim_le_of_dimAtMost cap))
  obtain ⟨b,r,sum,prod⟩ := prescribedCentreScalars u a
  have centre : centreOutput v (M.mapValue p) ![b,r]=u • v+a • M.mapValue p := by
    simp only [centreOutput,Matrix.cons_val_zero,Matrix.cons_val_one,neg_add_rev,←neg_smul,sum,prod,add_comm]
  have result := eval_centreOutput v (M.mapValue p) ![b,r] P
  change eval ![b,r] G=eval (centreOutput v (M.mapValue p) ![b,r]) P at result
  rw [zero,map_zero,centre,evaluate,map_add,map_smul,map_smul] at result
  exact result.symm

end DimensionGrowth.PlaneConicFour
