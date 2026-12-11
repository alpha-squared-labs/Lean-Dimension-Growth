/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputTripleAxisDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputCubeResidualRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputDoubleAxisProjective
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSimpleAxisProjective
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelNonoppositeReduction

/-! A triple root with a stable free plane admits the complete cube
table on the original residue field. Only genuinely moving conjugate
planes are required as input to the remaining six-output estimate. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth
open SixOutputMixedFrame

/-- Nonopposite rows for a geometric free plane with a distinct Galois
conjugate, in the ten original effective coordinates of the cubic. -/
def SixOutputTripleMovingRows : Prop :=
  ∃ (p z b : ℕ) (T : List (ℝ × ℕ)) (C : ℝ), 0≤C ∧ (∀ r∈T,6*r.1-r.2≤34) ∧
    ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k 10 6 4)
      (li : LinearIndependent (Alg k) E.H), max 3 p<ringChar k → geoForm 3 E.F →
      sixOutputTripleAxisSystem (endpointNormalForms E li) →
      (∃ σ : Alg k ≃ₐ[k] Alg k, geometricPlaneAction 10 σ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E) →
      ∃ Z : Set (Vec (Alg k) 10),complexity Z z ∧ codimAtLeast Z 2 ∧
        ∀ ψ : AddChar k ℂ, ψ≠1 → rows (fun v ↦ if front v=0 then 0 else
          scalarPiece ψ E.F {x | ¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front v) (back v)) T b C

theorem sixOutput_tripleAxis_rows_of_moving (movingRows : SixOutputTripleMovingRows) :
    SingleLineEffectiveRowsOn 6 (fun _ _ M ↦ sixOutputTripleAxisSystem M) := by
  obtain ⟨p,z,b,T,C,cp,budget,moving⟩ := movingRows
  obtain ⟨A,b',ap,splitRows⟩ := SixOutputCube.split_cube_rows
  let T' : List (ℝ × ℕ) := [(5,0),(6,2),(0,0),(6,3),(13/2,5),(7,8)] ++
    finiteSupportTable (RationalPlaneZeroCentre.splitCentreRow 6)
  refine ⟨p,max z 22,20+b+b',T++T',max C A,cp.trans (le_max_left ..),?_,?_⟩
  · intro r hr
    have est := (List.mem_append.mp hr).elim (budget r) (SixOutputPureAxis.split_row_budget r)
    exact est.trans (by norm_num)
  intro k _ _ F high geo model
  let K := Alg k
  have large : 3<ringChar k := (le_max_left ..).trans_lt high
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3:k) := ⟨fun h ↦ large.not_ge
    (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa using h)))⟩
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr (NeZero.ne (3:k))⟩
  have size : 3<Fintype.card k :=
    large.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨M,⟨L,onto,form⟩,shape⟩ := model
  have dims : finrank K (Vec K 10)=finrank K (Vec K 6 × Vec K 4) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k 10 6 4 := ⟨F,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,
    fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,form⟩
  by_cases moved : ∃ σ : K ≃ₐ[k] K,geometricPlaneAction 10 σ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E
  · obtain ⟨Z,cx,cod,r⟩ := moving k E M.independent high geo shape moved
    exact ⟨Z,cx.enlarge (le_max_left ..),cod,fun ψ nt ↦ rows_extendTable (n:=20) (r ψ nt)
      (fun _ h ↦ List.mem_append_left _ h) (by omega) (by omega) (le_max_left ..)⟩
  push Not at moved
  obtain ⟨e,H,cube,read⟩ := sixOutput_tripleAxis_rationalFrame_of_stable geo.1 M J form shape
    (fun σ x hx ↦ show extendVec σ.toRingHom x∈geometricEndpointFreePlane E from
      moved σ ▸ (show extendVec σ.toRingHom x∈geometricPlaneAction 10 σ (geometricEndpointFreePlane E) from ⟨x,hx,rfl⟩))
  obtain ⟨e',g,gform⟩ := sixOutput_tripleAxis_splitFrame (Finset.univ : Finset k) (by simpa using (by omega : 2<Fintype.card k))
    F e H cube read
  obtain ⟨Z,cx,cod,mask⟩ := simpleAxis_deletedLocus e'
  refine ⟨Z,cx.enlarge (le_max_right ..),cod,fun ψ nt ↦ ?_⟩
  obtain ⟨S,cert,cap⟩ := splitRows k F geo.1 e' g gform size ψ nt (by omega) (by omega)
  apply rows_extendTable (A:=T') (b:=b') (c:=A) _ (fun _ h ↦ List.mem_append_right _ h)
    (by omega) (by omega) (le_max_right ..)
  refine ⟨S,cert,fun v ↦ ?_⟩
  obtain ⟨r,hr,inside,bound⟩ := cap v
  refine ⟨r,hr,inside,?_⟩
  by_cases h : front v=0
  · simpa only [h,ite_true,norm_zero] using (norm_nonneg _).trans bound
  · simpa only [h,ite_false,mask] using bound

end DimensionGrowth
