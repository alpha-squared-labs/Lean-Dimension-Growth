/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneParameterClosure
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ParameterSurfaceHeights
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinearPointHeights
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights

/-! Rational chart coordinates, base change, and the actual relative
Plücker heights in the parameter-surface estimate. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem planePluckerVector_extend {k E : Type} [Field k] [Field E] (ι : k →+* E)
    (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (W : Vec k 9) :
    planePluckerVector e (extendVec ι W) = extendVec ι (planePluckerVector e W) := by
  funext j
  let A : Matrix (Fin 3) (Fin 6) k := Matrix.of fun i l ↦
    Sum.elim ((1 : Matrix (Fin 3) (Fin 3) k) i) ((entryMatrix W) i) (e.symm l)
  rw [show extendVec ι (planePluckerVector e W) j = ι (rowMinor A (finFunctionFinEquiv.symm j)) from rfl,
    ← rowMinor_map]
  unfold planePluckerVector planeChartPlucker
  apply congrArg (fun M : Matrix (Fin 3) (Fin 6) E ↦ rowMinor M
    ((finFunctionFinEquiv : (Fin 3 → Fin 6) ≃ Fin 216).symm j))
  ext i l
  cases eq : e.symm l with
  | inl u => simp [A, eq, Matrix.one_apply, apply_ite ι]
  | inr u => simp [A, eq, entryMatrix, extendVec]

theorem chartSection_extend {k E : Type} [Field k] [Field E] (ι : k →+* E)
    {r s n : ℕ} (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s)) (x : Vec k n) (hx : x ∈ chartSection e W) :
    extendVec ι x ∈ chartSection e (extendVec ι W) := by
  intro j
  simpa only [extendVec, map_sum, map_mul] using congrArg ι (hx j)

/-- A subspace and its scalar extension have the same pivot chart. -/
theorem subspace_frameChart {K : Type} [Field K] {r s n : ℕ} (dim : r+s=n)
    (U : Submodule K (Vec K n)) (rank : finrank K U = r) :
    ∃ (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec K (r*s)), U = LinearMap.range (chartSectionMap e W) ∧
      (baseSpace U : Set _) = chartSection e (extendVec (algebraMap K (Alg K)) W) := by
  let b := finBasisOfFinrankEq K U rank
  let A := Matrix.of (fun i : Fin r ↦ (b i : Vec K n))
  have hi : LinearIndependent K A.row := b.linearIndependent.map' U.subtype U.ker_subtype
  obtain ⟨e, pivot⟩ := independentFrame_pivot (r := r) (s := s) A hi dim
  let W := grassmannChartCoordinates e A
  let V := LinearMap.range (chartSectionMap e W)
  have rows := (containingChart_iff_rows e A W).mp (contains_of_span e A A
    (fun i ↦ Submodule.subset_span (Set.mem_range_self i)) pivot)
  have sub : U ≤ V := by
    rw [← subspaceBasis_span b]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (chartSectionMap_range e W).symm ▸ rows i
  have rV : finrank K V = r := (LinearMap.finrank_range_of_inj (chartSectionMap_injective e W)).trans (finrank_fin_fun K)
  have eq := Submodule.eq_of_le_of_finrank_eq sub (rank.trans rV.symm)
  let ι := algebraMap K (Alg K)
  let V' := LinearMap.range (chartSectionMap e (extendVec ι W))
  have sub' : baseSpace U ≤ V' := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    have onV : x ∈ chartSection e W := (chartSectionMap_range e W).le (sub hx)
    exact (chartSectionMap_range e _).ge (chartSection_extend ι e W x onV)
  have rV' : finrank (Alg K) V' = r :=
    (LinearMap.finrank_range_of_inj (chartSectionMap_injective e _)).trans (finrank_fin_fun _)
  have eq' := Submodule.eq_of_le_of_finrank_eq sub' ((baseSpace_finrank U).trans (rank.trans rV'.symm))
  refine ⟨e, W, eq, ?_⟩
  rw [eq']
  exact chartSectionMap_range e _

/-- Every rational plane has a chart over K, and the same pivot chart,
with the extended coefficients, describes its entire geometric plane. -/
theorem rationalPlane_chart {K : Type} [Field K] (U : Submodule K (Vec K 6)) (rank : finrank K U = 3) :
    ∃ (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (W : Vec K 9), U = LinearMap.range (chartSectionMap e W) ∧
      (baseSpace U : Set _) = chartSection e (extendVec (algebraMap K (Alg K)) W) := by
  exact subspace_frameChart (r := 3) (s := 3) rfl U rank

/-- Count the rational chart matrices whose ordered minors lie on a
geometric component, with the height measured on their original plane. -/
theorem planeChart_parameters_atHeight (K : Type) [Field K] [NumberField K]
    (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (P : Ideal (Poly (Alg K) 216)) (prime : IsProjectiveIdeal P)
    {R c : ℝ} (bound : CardBound (atHeight (geometricIdealPoints K P) R) c) :
    CardBound {W : Vec K 9 | planePluckerVector e (extendVec (algebraMap K (Alg K)) W) ∈ zeroLocus (Alg K) P ∧
      planeHeight (LinearMap.range (chartSectionMap e W)) ≤ R} c := by
  let ι := algebraMap K (Alg K)
  let T := {W : Vec K 9 | planePluckerVector e (extendVec ι W) ∈ zeroLocus (Alg K) P ∧
    planeHeight (LinearMap.range (chartSectionMap e W)) ≤ R}
  have into : Set.MapsTo (planePluckerPoint e) T (atHeight (geometricIdealPoints K P) R) := by
    intro W hw
    let p := planePluckerPoint e W
    obtain ⟨s, eq⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp
      (show Projectivization.mk K p.rep p.rep_ne_zero =
        Projectivization.mk K (planePluckerVector e W) (planePluckerVector_ne_zero e W) from p.mk_rep)
    have lift : ι s • planePluckerVector e (extendVec ι W) = extendVec ι p.rep := by
      rw [planePluckerVector_extend, ← eq]
      exact funext fun i ↦ (map_mul ι s (planePluckerVector e W i)).symm
    refine ⟨?_, (planePluckerPoint_height K e W).trans_le hw.2⟩
    change extendVec ι p.rep ∈ zeroLocus (Alg K) P
    rw [← lift]
    exact homogeneous_zeroLocus_smul P prime.1 hw.1 _
  have inj := (planePluckerPoint_injective (k := K) e).injOn (s := T)
  exact ⟨Set.Finite.of_injOn into inj bound.1,
    (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ into inj bound.1)).trans bound.2⟩

end DimensionGrowth
