/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeRayCharts
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! Outside a codimension-seven set in the original twelve transverse
parameters, every nonzero ternary displacement in the opposite sum
already satisfies the exponent-six row. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel

theorem oppositeTransform_nonzero_rows :
    ∃ B,∀ (k : Type) [Field k] [Fintype k] (M : SixPolarBinaryModel k), ringChar k≠2 →
      ∃ S : Set (Vec (Alg k) 12),complexity S B ∧ codimAtLeast S 7 ∧
        ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2),p≠0 →
          ‖M.oppositeTransform ψ p l v d h w‖≤(residueSize k)^7 ∧
          (¬geomGrid S (Fin.append (Fin.append p h) (Fin.append v w)) →
            ‖M.oppositeTransform ψ p l v d h w‖≤(residueSize k)^6) := by
  classical
  obtain ⟨A,bounded⟩ := parametrizedImage_complexity 5 0 12 6 2
  let I := Bool × Fin 3 × Fin 3
  let e := Fintype.equivFin I
  refine ⟨12+Fintype.card I*A,?_⟩
  intro k _ _ M odd
  let : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let K := Alg k
  let ι := algebraMap k K
  obtain ⟨u,z,_,_,cover⟩ := fiveTernary_jacobianRank_twoRays M.ternary
  let ray (i : I) := if i.1 then u else z
  choose F deg read using fun i : I ↦ M.criticalRay_polynomials (ray i) i.2.1 i.2.2
  let P (i : I) (q : Fin 12) := geometric (F i q)
  let Y (i : Fin (Fintype.card I)) := parametrizedImage (a:=0) (m:=12) (Set.univ : Set (Vec K 5)) (P (e.symm i))
  let S := ⋃ i,Y i
  have all : complexity (Set.univ : Set (Vec K 5)) 6 := by
    let H : Chart K 5 := ⟨[],[]⟩
    exact ⟨by decide,[H],by simp,by simp [H,Chart.bounded],by simp [H,Chart.carrier]⟩
  have cx (i) : complexity (Y i) A := bounded K _ _ all (fun q ↦ by
    simpa only [P,geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using deg (e.symm i) q)
  have dim (i) : dimAtMost (Y i) 5 := dimAtMost_of_affineDim_le _ ((parametrizedImage_dimension _ _).trans
    (by rw [affineDim_univ];norm_num))
  refine ⟨S,complexity_iUnion_fin Y cx,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (dimAtMost_iUnion_fin Y dim)⟩,?_⟩
  intro ψ nt p l v d h w np
  have core := M.oppositeTransform_joined_rows ψ nt odd p l v d h w
  refine ⟨core.2 np,fun off ↦ ?_⟩
  by_cases good : M.factor p≠0 ∨ Function.Injective (M.criticalMap p h)
  · exact core.1 good
  have zero : M.factor p=0 := not_ne_iff.mp (fun reg ↦ good (Or.inl reg))
  have bad : ¬Function.Injective (M.criticalMap p h) := fun inj ↦ good (Or.inr inj)
  have low : (jacobian M.ternary.outputs p).rank≤2 := by
    let J := (jacobian M.ternary.outputs p).mulVecLin
    by_contra! full
    have balance := J.finrank_range_add_finrank_ker
    rw [finrank_fin_fun,Matrix.finrank_range_mulVecLin] at balance
    have bot : J.ker=⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact bad (fun a b same ↦ LinearMap.ker_eq_bot.mp bot (congrArg Prod.fst same))
  by_cases hit : (v,w)∈(M.criticalMap p h).range
  · obtain ⟨j,m,a,b,repr⟩ := M.criticalMap_twoColumns p h bad hit
    have res (t : Bool) (c : k) (eq : c • ray (t,j,m)=p) : geomGrid S (Fin.append (Fin.append p h) (Fin.append v w)) := by
      let i : I := (t,j,m)
      let x : Vec k 5 := ![c,h 0,h 1,a,b]
      have model := read i c a b h
      change c • ray i=p at eq
      rw [eq] at model
      change (fun j ↦ eval x (F i j))=Fin.append (Fin.append p h) (Fin.append
        (M.criticalMap p h (a • Pi.single j 1+b • Pi.single m 1)).1
        (M.criticalMap p h (a • Pi.single j 1+b • Pi.single m 1)).2) at model
      rw [repr] at model
      change _∈⋃ i,Y i
      apply Set.mem_iUnion.mpr
      refine ⟨e i,?_⟩
      change _∈parametrizedImage (a:=0) (m:=12) (Set.univ : Set (Vec K 5)) (P (e.symm (e i)))
      rw [e.symm_apply_apply]
      refine ⟨extendVec ι x,Set.mem_univ _,0,?_⟩
      have app : Fin.append (extendVec ι x) (0:Vec K 0)=extendVec ι x := by funext q;fin_cases q <;> rfl
      funext q
      rw [app]
      exact (MvPolynomial.map_eval ι x (F i q)).symm.trans (congrArg ι (congrFun model q))
    rcases cover p low with hu|hz
    · obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp hu
      exact (off (res true c eq)).elim
    · obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp hz
      exact (off (res false c eq)).elim
  rw [M.oppositeTransform_critical_outside ψ nt p l v d h w zero hit,norm_zero]
  exact pow_nonneg (Nat.cast_nonneg _) _

end DimensionGrowth.SixPolarBinaryModel
