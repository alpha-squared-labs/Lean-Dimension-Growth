/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldHessianIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.LargeFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SingularCurveSections

/-! Two points of a secant line to the singular locus, in vector
coordinates. Absorb the two coefficients of the first point into the
singular vectors. Only the two coefficients of the second point remain. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

def singularSecantPairs {n : ℕ} (F : Poly k n) : Set (Vec k (n+n)) :=
  {z | ∃ u ∈ singularCone F, ∃ v ∈ singularCone F, ∃ a b : k,
    Fin.append (u+v) (a • u+b • v) = z}

theorem sevenfold_singularSecantPairs_dimension [IsAlgClosed k] {F : Poly k 9}
    (small : affineDim (singularCone F) ≤ 4) :
    (∃ b, complexity (singularSecantPairs F) b) ∧ dimAtMost (singularSecantPairs F) 10 := by
  let U := (singularChart F).product (singularChart F)
  let l (i : Fin 9) : Poly k (18+2) := X ((i.castAdd 9).castAdd 2)
  let r (i : Fin 9) : Poly k (18+2) := X ((i.natAdd 9).castAdd 2)
  let t (i : Fin 2) : Poly k (18+2) := X (i.natAdd 18)
  let out := Fin.append (fun i ↦ l i+r i) (fun i ↦ t 0*l i+t 1*r i)
  have mem (z : Vec k 18) : z ∈ U.carrier ↔ z ∘ Fin.castAdd 9 ∈ singularCone F ∧
      z ∘ Fin.natAdd 9 ∈ singularCone F := by
    rw [show U = _ from rfl,Chart.product_mem,singularChart_carrier]
  have value (z : Vec k 18) (w : Vec k 2) :
      (fun i ↦ eval (Fin.append z w) (out i)) =
        Fin.append ((z ∘ Fin.castAdd 9)+(z ∘ Fin.natAdd 9)) (w 0 • (z ∘ Fin.castAdd 9)+w 1 • (z ∘ Fin.natAdd 9)) := by
    funext i
    cases i using Fin.addCases (m := 9) (n := 9) with
    | left j => simp [out,l,r]
    | right j =>
      simp only [out,Fin.append_right,l,r,t,map_add,map_mul,eval_X,Fin.append_left,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
  have blocks (u v : Vec k 9) : Fin.append u v ∘ Fin.castAdd 9 = u ∧ Fin.append u v ∘ Fin.natAdd 9 = v :=
    ⟨funext fun _ ↦ Fin.append_left ..,funext fun _ ↦ Fin.append_right ..⟩
  have eq : singularSecantPairs F = parametrizedImage U.carrier out := by
    ext z
    constructor
    · rintro ⟨u,hu,v,hv,a,b,rfl⟩
      have ⟨left,right⟩ := blocks u v
      refine ⟨Fin.append u v,(mem _).mpr (by rw [left,right]; exact ⟨hu,hv⟩),![a,b],?_⟩
      rw [value,left,right]; rfl
    · rintro ⟨w,hw,c,rfl⟩
      exact ⟨_,((mem w).mp hw).1,_,((mem w).mp hw).2,c 0,c 1,(value w c).symm⟩
  rw [eq]
  obtain ⟨b,hb⟩ := U.exists_bound
  let d := Finset.univ.sup fun i ↦ (out i).totalDegree
  obtain ⟨c,complex⟩ := parametrizedImage_complexity 18 2 18 (18+b+1) d
  have ds : dimAtMost (singularChart F).carrier 4 := singularChart_carrier F ▸ dimAtMost_of_affineDim_le _ small
  have base : dimAtMost U.carrier 8 := Chart.product_dimension _ _ ds ds
  exact ⟨⟨c,complex k _ out (Chart.complexity_carrier hb) fun i ↦
    Finset.le_sup (f := fun j ↦ (out j).totalDegree) (Finset.mem_univ i)⟩,
    dimAtMost_of_affineDim_le _ ((parametrizedImage_dimension _ out).trans
      (add_le_add (affineDim_le_of_dimAtMost base) (le_refl 2)))⟩

/-- At a general point of the eight-dimensional cubic cone the secant
fibre and the singular part of the Hessian kernel both have dimension at
most two. The same exceptional set works for the two assertions. -/
theorem sevenfold_generalContactTests [IsAlgClosed k] [CharZero k] {F : Poly k 9}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (rank : 8 ≤ effective F)
    (small : affineDim (singularCone F) ≤ 4) :
    ∃ Z : Set (Vec k 9), dimAtMost Z 7 ∧ ∀ x ∉ Z, eval x F = 0 →
      dimAtMost {p ∈ singularCone F | (hessian F x).mulVec p = 0} 2 ∧
      dimAtMost {v : Vec k 9 | Fin.append x v ∈ singularSecantPairs F} 2 := by
  obtain ⟨Y,dimY,kernels⟩ := sevenfold_generalSingularKernel hom irr rank small
  obtain ⟨⟨b,comp⟩,dim⟩ := sevenfold_singularSecantPairs_dimension small
  obtain ⟨_,cover⟩ := largeFibreCover 9 9 b 7 2
  obtain ⟨T,_,dimT,contains⟩ := cover k _ comp dim
  refine ⟨Y ∪ T,dimAtMost_union dimY dimT,?_⟩
  intro x off onF
  exact ⟨kernels x (fun hx ↦ off (Or.inl hx)) onF,not_not.mp fun big ↦ off (Or.inr (contains big))⟩

end DimensionGrowth
