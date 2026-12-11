/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneExceptionalCentre
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricEndpointGeometry
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricEndpointGeometry
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.NonzeroCentreLevels
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourFibreDimensions

/-! Output pencils on the nonzero-x centre of the mixed rank-one quadric.
The ambient output fibre has a free fourth coordinate. A nonzero separator
on the scalar plane imposes a second dimension drop. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineRankOneQuadric
open SingleLineOrdinaryRuling
variable {k : Type} [Field k] [IsAlgClosed k]
variable (G : Poly k 4) (hom : G.IsHomogeneous 3)

def projection : SquareProjection (normal G hom) where
  P := LinearMap.funLeft k k (![0,1] : Fin 2 → Fin 4)
  R := LinearMap.funLeft k k (![0,2,1] : Fin 3 → Fin 4)
  ontoP := LinearMap.funLeft_surjective_of_injective k k _ (by decide : Function.Injective (![0,1] : Fin 2 → Fin 4))
  ontoR := LinearMap.funLeft_surjective_of_injective k k _ (by decide : Function.Injective (![0,2,1] : Fin 3 → Fin 4))
  read x := by rw [normal_value];funext i;fin_cases i <;> first | rfl | exact mul_comm _ _
  base x hx := by
    have a : x 0=0 := congrFun hx 0
    have b : x 1=0 := congrFun hx 1
    rw [normal_value];funext i;fin_cases i <;> simp [output,a,b]

def regular (p v : Vec k 4) := {q∈twoEndpointFiber (normal G hom) p v |
  ((back q 0+back q 1) • front q+back q 1 • p) 1≠0}

private theorem liveLevel (v : Vec k 4) (nv : v 1≠0) : dimAtMost ((normal G hom).fiber v) 1 := by
  let M := normal G hom
  let L := LinearMap.funLeft k k (Fin.castSucc : Fin 3 → Fin 4)
  have sur : Function.Surjective L := LinearMap.funLeft_surjective_of_injective k k _ (Fin.castSucc_injective 3)
  have rk := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
  have line (z : Vec k 3) : dimAtMost {x | L x=z} 1 := by
    simpa [show finrank k L.ker=1 by omega] using affineLinearFibre_dimension L z
  rcases (M.fiber v).eq_empty_or_nonempty with empty|⟨p,hp⟩
  · exact Or.inl empty
  apply dimAtMost_subset _ (dimAtMost_union (line (L p)) (line (-L p)))
  intro x hx
  have ep : output p=v := (normal_value G hom p).symm.trans hp
  have eq : output x=output p := ((normal_value G hom x).symm.trans hx).trans ep.symm
  have sq : x 1^2=p 1^2 := congrFun eq 1
  have a : x 1*x 0=p 1*p 0 := congrFun eq 2
  have b : x 1*x 2=p 1*p 2 := congrFun eq 3
  have np : p 1≠0 := fun z ↦ nv (by simpa [output,z] using (congrFun ep 1).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with eq|eq
  · rw [eq] at a b
    exact Or.inl (funext fun i ↦ by fin_cases i <;> first | exact eq | exact mul_left_cancel₀ np a | exact mul_left_cancel₀ np b)
  · rw [eq,neg_mul] at a b
    have h : x 0= -p 0 := mul_left_cancel₀ np (by linear_combination -a : p 1*x 0=p 1*(-p 0))
    have j : x 2= -p 2 := mul_left_cancel₀ np (by linear_combination -b : p 1*x 2=p 1*(-p 2))
    exact Or.inr (funext fun i ↦ by fin_cases i <;> first | exact eq | exact h | exact j)

private theorem regular_dimension (p v : Vec k 4) (A : Chart k 2) {d : ℕ} (bound : dimAtMost A.carrier d)
    (cap : ∀ q∈regular G hom p v,back (m:=4) q∈A.carrier) : dimAtMost (regular G hom p v) (↑(d+1 : ℕ)) := by
  let M := normal G hom
  apply dimAtMost_subset _ (endpointCentre_cut_dimension (d:=d) (e:=1) M p v 1 A bound (fun _ _ ↦ liveLevel G hom _))
  rintro q h
  let t := front (n:=2) q
  let a := back (m:=4) q
  have read : M.mapValue ((a 0+a 1) • t+a 1 • p)=centreOutput v (M.mapValue p) a := twoEndpoint_clearedCentre M p v h.1
  have active : centreOutput v (M.mapValue p) a 1≠0 := by rw [←read,normal_value];exact pow_ne_zero 2 h.2
  have ac : a∈A.carrier := cap q h
  rw [←show Fin.append t a=q from Fin.append_castAdd_natAdd]
  exact (Chart.meet_mem ..).mpr ⟨(centreLevelChart_mem M p v 1 t a).mpr
    ⟨read,right_ne_zero_of_mul h.1.1,active⟩,(A.pullCoordinates_mem ..).mpr (by simpa only [Function.comp_def,Fin.append_right] using ac)⟩

theorem regular_dimension_le (p v : Vec k 4) : dimAtMost (regular G hom p v) 3 := by
  let A : Chart k 2 := ⟨[],[]⟩
  have all : A.carrier=Set.univ := by ext; simp [A,Chart.carrier]
  exact regular_dimension G hom p v A (d:=2) (all ▸ Or.inr ⟨2,affineDim_univ 2,le_rfl⟩) (fun _ _ ↦ all ▸ Set.mem_univ _)

theorem regular_pencil (p v : Vec k 4) (large : 3≤affineDim (regular G hom p v)) (s a : k) :
    eval (s • v+a • (normal G hom).mapValue p) (projection G hom).coneEquation=0 := by
  let M := normal G hom
  let B := projection G hom
  let Q := aeval (centreOutputPolys v (M.mapValue p)) B.coneEquation
  have value (z : Vec k 2) : eval z Q=eval (centreOutput v (M.mapValue p) z) B.coneEquation := by
    change aeval (R:=k) z (aeval _ B.coneEquation)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    exact congrArg (fun x : Vec k 4 ↦ eval x B.coneEquation) (funext fun i ↦ centreOutput_eval _ _ i _)
  have zero : Q=0 := by
    by_contra nz
    let A : Chart k 2 := ⟨[Q],[]⟩
    have cap : ∀ q∈regular G hom p v,back (m:=4) q∈A.carrier := by
      intro q h
      have eq : M.mapValue ((back q 0+back q 1) • front q+back q 1 • p)=centreOutput v (M.mapValue p) (back q) := twoEndpoint_clearedCentre M p v h.1
      have van : eval (back (m:=4) q) Q=0 := (value _).trans (eq ▸ B.cone_zero _)
      simpa [A,Chart.carrier] using van
    have d := regular_dimension G hom p v A (d:=1)
      (by simpa [A,Chart.carrier] using hypersurface_dimAtMost (d:=1) nz) cap
    exact (by decide : ¬(3:WithBot ℕ∞)≤2) (large.trans (affineDim_le_of_dimAtMost d))
  obtain ⟨b,r,sum,prod⟩ := prescribedCentreScalars s a
  have eq : centreOutput v (M.mapValue p) ![b,r]=s • v+a • M.mapValue p := by
    simp only [centreOutput,Matrix.cons_val_zero,Matrix.cons_val_one,neg_add_rev,←neg_smul,sum,prod,add_comm]
  rw [←eq,←value,zero,map_zero]

end DimensionGrowth.SingleLineRankOneQuadric
