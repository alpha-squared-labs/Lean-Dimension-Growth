/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveMarkedEndpoint
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.QuotientAdmissibleOpen
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry

/-! The same marked hyperplane and standard endpoint in the effective and original coordinates at
the large prime of the count for four normal variables with positive-dimensional base. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- All fields used by the single transform and the paired transforms,
together with their common original residue-field mask. -/
structure PlaneConicFiveEndpointData {k : Type} [Field k] {n : ℕ} (F : Poly k n) (r : ℕ) where
  quotient : Vec k n →ₗ[k] Vec k 9
  endpoint : Endpoint k 9 5 4
  conic : Mat (Alg k) 3
  hyperplane : Submodule k (Vec k n)
  onto : Function.Surjective quotient
  effective_eq : effective F=9
  equation : F=linearPullback quotient endpoint.F
  symmetric : conic.IsSymm
  rank : r≤conic.rank
  outputs : ∀ z,(fun i ↦ eval z (endpoint.H i))=planeConicFiveValues conic z
  normalOpen : endpoint.normalOpen={u | u 0≠0}
  complexity_open : complexity endpoint.openSet 15
  dimension : finrank k hyperplane+1=n
  originalOpen : (quotient.toMatrix'.map (algebraMap k (Alg k))).mulVecLin ⁻¹' endpoint.openSet=
    (baseSpace hyperplane : Set (Vec (Alg k) n))ᶜ
  admissible : admissibleOpen (baseSpace hyperplane) (baseSpace hyperplane : Set (Vec (Alg k) n))ᶜ (n+15)

/-- This data exists over the original finite field in every characteristic
above three. Neither the normal frame nor either component has to descend. -/
theorem planeConicFive_originalMask {k : Type} [Field k] [Fintype k] {n r : ℕ} (F : Poly k n)
    (char : 3<ringChar k) (geo : geoForm 3 F) (shape : geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic r) :
    Nonempty (PlaneConicFiveEndpointData F r) := by
  obtain ⟨eff,G,L,sur,eq,geoG,_,std⟩ := planeConicFive_residueQuotient F char geo shape
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero (by omega : ringChar k≠2))⟩
  obtain ⟨H,E,A,sym,rank,rk,ef,outs,normalOpen,openSet,_,size⟩ := planeConicFive_markedEndpoint G geoG.1 std
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  let D := H.comap L
  have dr := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dr
  have dim : finrank k D+1=n := by have := quotientComap_finrank L sur H;change finrank k (H.comap L)+1=n;omega
  have marked : P ⁻¹' E.openSet=(baseSpace D : Set (Vec (Alg k) n))ᶜ := by
    rw [openSet,show baseSpace D=(baseSpace H).comap P from baseSpace_quotientComap L sur H];rfl
  have one : admissibleOpen (baseSpace H) E.openSet 15 := by
    refine ⟨size,[baseSpace H],by simp,by simp,?_,?_,E.descent⟩
    · intro U mem
      rw [List.mem_singleton] at mem
      subst U
      rw [baseSpace_finrank,rk]
    · rw [openSet];ext;simp
  have adm := admissibleOpen_quotientPreimage L one (geometricQuotient_surjective L sur)
  change admissibleOpen ((baseSpace H).comap P) (P ⁻¹' E.openSet) (n+15) at adm
  rw [marked,←baseSpace_quotientComap L sur H] at adm
  exact ⟨⟨L,E,A,D,sur,eff,ef ▸ eq,sym,rank,outs,normalOpen,size,dim,marked,adm⟩⟩

/-- Membership in the effective endpoint agrees with deleting the one
actual ground-field hyperplane, in the original finite-field grid. -/
theorem planeConicFive_originalMask_points {k : Type} [Field k] {n r : ℕ} {F : Poly k n}
    (D : PlaneConicFiveEndpointData F r) (x : Vec k n) :
    geomGrid D.endpoint.openSet (D.quotient x) ↔ x∉D.hyperplane := by
  let η := algebraMap k (Alg k)
  have descend : extendVec η x∈baseSpace D.hyperplane ↔ x∈D.hyperplane := by
    change x∈planeFieldPoints k (baseSpace D.hyperplane) ↔ _
    have eq : planeFieldPoints k (baseSpace D.hyperplane)=D.hyperplane := planeFieldPoints_extension (L:=Alg k) D.hyperplane
    rw [eq]
  change extendVec η (D.quotient x)∈D.endpoint.openSet ↔ _
  rw [←geometricQuotient_extendVec]
  have same := Set.ext_iff.mp D.originalOpen (extendVec η x)
  exact same.trans (not_congr descend)

end DimensionGrowth
