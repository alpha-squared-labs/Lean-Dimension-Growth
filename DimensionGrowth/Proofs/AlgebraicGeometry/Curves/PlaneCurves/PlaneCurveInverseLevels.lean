/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Polynomial phases on the graph of the reciprocal of the second
coordinate of a geometrically integral plane curve. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {K : Type} [Field K]

def planeCurveInverseGraph (F : Poly K 2) : Set (Vec K 3) :=
  {x | eval ![x 0,x 1] F=0 ∧ x 1*x 2=1}

private theorem inverseGraph_coordinates (F : Poly K 2) {x : Vec K 3} (hx : x∈planeCurveInverseGraph F) :
    x 1≠0 ∧ x=![x 0,x 1,(x 1)⁻¹] := by
  refine ⟨fun h ↦ by simpa [h] using hx.2,?_⟩
  have eq := eq_inv_of_mul_eq_one_right hx.2
  funext i;fin_cases i <;> simp [eq]

private theorem inverseGraph_numerator (P : Poly K 3) :
    ∃ (d : ℕ) (N : Poly K 2),∀ (x y : K),y≠0 →
      eval ![x,y] N=y^d*eval ![x,y,y⁻¹] P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,by simp⟩
  | add P Q hp hq =>
    obtain ⟨d,A,ha⟩ := hp
    obtain ⟨e,B,hb⟩ := hq
    refine ⟨d+e,X 1^e*A+X 1^d*B,?_⟩
    intro x y ny
    simp [ha x y ny,hb x y ny,pow_add];ring
  | mul_X P i hp =>
    obtain ⟨d,A,ha⟩ := hp
    fin_cases i
    · refine ⟨d,A*X 0,?_⟩
      intro x y ny;simp [ha x y ny,mul_assoc]
    · refine ⟨d,A*X 1,?_⟩
      intro x y ny;simp [ha x y ny,mul_assoc]
    · refine ⟨d+1,A,?_⟩
      intro x y ny
      simp [ha x y ny,pow_succ]
      field_simp

theorem planeCurveInverse_finiteLevels [IsAlgClosed K] (F : Poly K 2) (irr : Irreducible F)
    (P : Poly K 3) (varies : ¬∃ c : K,∀ x∈planeCurveInverseGraph F,eval x P=c) (c : K) :
    {x | x∈planeCurveInverseGraph F ∧ eval x P=c}.Finite := by
  obtain ⟨d,N,val⟩ := inverseGraph_numerator P
  let Q := N-C c*X 1^d
  have cleared (x y : K) (ny : y≠0) : eval ![x,y] Q=y^d*(eval ![x,y,y⁻¹] P-c) := by
    simp [Q,val x y ny];ring
  have proper : ¬F∣Q := by
    rintro ⟨R,eq⟩
    apply varies
    refine ⟨c,fun x hx ↦ ?_⟩
    obtain ⟨ny,coord⟩ := inverseGraph_coordinates F hx
    have z : eval ![x 0,x 1] Q=0 := by rw [eq,map_mul,hx.1,zero_mul]
    rw [cleared _ _ ny,mul_eq_zero] at z
    rw [coord]
    exact sub_eq_zero.mp (z.resolve_left (pow_ne_zero _ ny))
  let graph (v : Vec K 2) : Vec K 3 := ![v 0,v 1,(v 1)⁻¹]
  apply ((planeCurve_properCut_finite irr proper).image graph).subset
  rintro x ⟨hx,hp⟩
  obtain ⟨ny,coord⟩ := inverseGraph_coordinates F hx
  refine ⟨![x 0,x 1],⟨hx.1,?_⟩,coord.symm⟩
  change eval ![x 0,x 1] Q=0
  rw [cleared _ _ ny,←coord,hp,sub_self,mul_zero]

theorem planeCurveInverse_geometry {F : Poly K 2} {d : ℕ} (deg : F.totalDegree≤d) (nz : F≠0) [IsAlgClosed K] :
    complexity (planeCurveInverseGraph F) (3+(d+2)+1) ∧ dimAtMost (planeCurveInverseGraph F) 1 := by
  let I : Chart K 3 := ⟨[rename (Fin.castAdd 1) F,X 1*X 2-1],[]⟩
  have dc : (rename (Fin.castAdd 1) F).totalDegree≤d+2 := (totalDegree_rename_le ..).trans (by omega)
  have di : ((X 1*X 2-1 : Poly K 3)).totalDegree≤d+2 := (totalDegree_sub ..).trans
    (max_le ((totalDegree_mul ..).trans (by simp)) (by simp))
  have equation (x : Vec K 3) : x ∘ Fin.castAdd 1=![x 0,x 1] := by funext i;fin_cases i <;> rfl
  have mask : I.carrier=planeCurveInverseGraph F := by
    ext x;simp [I,Chart.carrier,planeCurveInverseGraph,eval_rename,equation,sub_eq_zero]
  have cx := Chart.complexity_carrier (b:=d+2) (show I.bounded (d+2) by simp [I,Chart.bounded,dc,di])
  rw [mask] at cx
  refine ⟨cx,?_⟩
  apply incidence_dimension_over_head (m:=2) (n:=1) (a:=1) (d:=0) _ cx _ (hypersurface_dimAtMost nz)
  · intro v hv
    change eval (v ∘ Fin.castAdd 1) F=0
    rw [equation];exact hv.1
  · intro x
    apply dimAtMost_zero_of_finite
    apply Set.Subsingleton.finite
    intro t ht s hs
    have val (u : Vec K 1) (mem : Fin.append x u∈planeCurveInverseGraph F) : x 1*u 0=1 := mem.2
    have ny : x 1≠0 := fun h ↦ by simpa [h] using val t ht
    have eq := mul_left_cancel₀ ny ((val t ht).trans (val s hs).symm)
    funext i;simpa only [Subsingleton.elim i 0] using eq

end DimensionGrowth
