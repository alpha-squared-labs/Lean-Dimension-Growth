/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryCriticalLineBound
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryCriticalKernel
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryCriticalCharts
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! In the twenty adapted parameters the stationary opposite critical
lines have codimension at least eight, uniformly in the base field. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel

theorem oppositeTransform_nonzero_stationaryLocus :
    ∃ B,∀ (k : Type) [Field k] [Fintype k] (M : SixPolarBinaryModel k), ringChar k≠2 →
      ∃ S : Set (Vec (Alg k) 20),complexity S B ∧ codimAtLeast S 8 ∧
        ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2),p≠0 →
          ¬geomGrid S (Fin.append (Fin.append (Fin.append p h) (Fin.append v w)) (Fin.append d l)) →
          ‖M.oppositeTransform ψ p l v d h w‖≤4*(residueSize k)^6*Real.sqrt (residueSize k) := by
  classical
  obtain ⟨A,bounded⟩ := parametrizedImage_complexity 12 0 20 13 2
  let I := Bool × Fin 3 × Fin 3
  let e := Fintype.equivFin I
  refine ⟨20+Fintype.card I*A,?_⟩
  intro k _ _ M odd
  let : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let K := Alg k
  let ι := algebraMap k K
  obtain ⟨u,z,nu,nz,cover⟩ := fiveTernary_jacobianRank_twoRays M.ternary
  let ray (b : Bool) := if b then u else z
  have nr (b) : ray b≠0 := by cases b <;> assumption
  choose dir nd kernel using fun b ↦ M.criticalKernel_on_ray (ray b) (nr b)
  choose F deg read using fun i : I ↦ M.criticalStationary_polynomials (ray i.1) (dir i.1) (nd i.1) i.2.1 i.2.2
  let P (i : I) (q : Fin 20) := geometric (F i q)
  let Y (i : Fin (Fintype.card I)) := parametrizedImage (a:=0) (m:=20) (Set.univ : Set (Vec K 12)) (P (e.symm i))
  let S := ⋃ i,Y i
  have all : complexity (Set.univ : Set (Vec K 12)) 13 := by
    let H : Chart K 12 := ⟨[],[]⟩
    exact ⟨by decide,[H],by simp,by simp [H,Chart.bounded],by simp [H,Chart.carrier]⟩
  have cx (i) : complexity (Y i) A := bounded K _ _ all (fun q ↦ by
    simpa only [P,geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using deg (e.symm i) q)
  have dim (i) : dimAtMost (Y i) 12 := dimAtMost_of_affineDim_le _ ((parametrizedImage_dimension _ _).trans
    (by rw [affineDim_univ];norm_num))
  refine ⟨S,complexity_iUnion_fin Y cx,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (dimAtMost_iUnion_fin Y dim)⟩,?_⟩
  intro ψ nt p l v d h w np off
  let q := residueSize k
  have q1 : 1≤q := Nat.one_le_cast.mpr Fintype.card_pos
  have stretch : q^6≤4*q^6*Real.sqrt q := by
    have s1 := Real.one_le_sqrt.mpr q1
    have p0 : 0≤q^6 := pow_nonneg (by linarith) _
    nlinarith [mul_nonneg p0 (sub_nonneg.mpr s1)]
  by_cases good : M.factor p≠0 ∨ Function.Injective (M.criticalMap p h)
  · exact ((M.oppositeTransform_joined_rows ψ nt odd p l v d h w).1 good).trans stretch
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
    let t := a • Pi.single j (1:k)+b • Pi.single m 1
    have pick : ∃ tag : Bool, ∃ c : k,c • ray tag=p := by
      rcases cover p low with left|right
      · exact ⟨true,Submodule.mem_span_singleton.mp left⟩
      · exact ⟨false,Submodule.mem_span_singleton.mp right⟩
    obtain ⟨tag,c,eq⟩ := pick
    have nc : c≠0 := fun h0 ↦ np (by simpa [h0] using eq.symm)
    have ker := kernel tag c h nc (eq ▸ bad)
    rw [eq] at ker
    apply M.oppositeTransform_line_bound ψ nt odd p l (dir tag) t v d h w zero (nd tag) ker repr
    intro stationary
    apply off
    let i : I := (tag,j,m)
    have model := read i c a b h d l
    change dot l (dir tag)+M.oppositePairing t (dir tag) (c • ray tag,d,h)=0 → ∃ x,
      (fun j ↦ eval x (F i j))=Fin.append (Fin.append (Fin.append (c • ray tag) h)
      (Fin.append (M.criticalMap (c • ray tag) h t).1 (M.criticalMap (c • ray tag) h t).2)) (Fin.append d l) at model
    rw [eq,repr] at model
    obtain ⟨x,hx⟩ := model stationary
    change _∈⋃ i,Y i
    apply Set.mem_iUnion.mpr
    refine ⟨e i,?_⟩
    change _∈parametrizedImage (a:=0) (m:=20) (Set.univ : Set (Vec K 12)) (P (e.symm (e i)))
    rw [e.symm_apply_apply]
    refine ⟨extendVec ι x,Set.mem_univ _,0,?_⟩
    have app : Fin.append (extendVec ι x) (0:Vec K 0)=extendVec ι x := by funext b;fin_cases b <;> rfl
    funext j
    rw [app]
    exact (MvPolynomial.map_eval ι x (F i j)).symm.trans (congrArg ι (congrFun hx j))
  rw [M.oppositeTransform_critical_outside ψ nt p l v d h w zero hit,norm_zero]
  exact (pow_nonneg (by linarith : 0≤q) 6).trans stretch

end DimensionGrowth.SixPolarBinaryModel
