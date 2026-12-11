/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreReductionTests
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TangentQuadricSections

/-! Preserve finiteness of the geometric lines on the cubic in the strong coefficient-height cutoff
and bound their number in the special fibre. All Grassmann chart tests
are defined over the coefficient ring, independently of characteristic. -/

public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical BigOperators
namespace DimensionGrowth

private theorem lineChart_reductionTests {R : Type} [CommRing R] (F : Poly R 4)
    (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a ∈ H, φ a = 0 ↔ ψ a = 0) →
      (lineChart e (map φ F)).carrier.Finite → (lineChart e (map ψ F)).carrier.Finite := by
  let ord := Fintype.equivFin (Fin 2 → Fin 4)
  let coord (u : Fin 2 → Fin 4) := lineTestVector e (fun i ↦ ((u i).val:R))
  let eqs := fun j ↦ aeval (coord (ord.symm j)) F
  have chart (k : Type) [Field k] (φ : R →+* k) : (lineChart e (map φ F)).carrier =
      {w : Vec k 4 | ∀ j, eval₂ φ w (eqs j) = 0} := by
    ext w
    rw [lineChart_grid]
    have test (u : Fin 2 → Fin 4) : eval₂ φ w (aeval (coord u) F) =
        eval (chartSectionMap e w (fun i ↦ ((u i).val:k))) (map φ F) := by
      let v := fun i ↦ ((u i).val:k)
      have spec (j) : eval₂Hom φ w (coord u j) = chartSectionMap e w v j := by
        rw [← lineTestVector_eval]
        obtain ⟨s,rfl⟩ := e.surjective j
        cases s <;> simp [coord,v,lineTestVector]
      change eval₂Hom φ w (aeval _ F) = _
      rw [map_aeval,eval_map]
      rw [show (eval₂Hom φ w).comp (algebraMap R (Poly R 4)) = φ from RingHom.ext (eval₂Hom_C φ w)]
      exact congrArg (fun h ↦ eval₂ φ h F) (funext spec)
    change _ ↔ ∀ j, eval₂ φ w (eqs j) = 0
    constructor
    · exact fun vanish j ↦ (test _).trans (vanish _)
    · intro vanish u
      rw [← test]
      simpa only [eqs,Equiv.symm_apply_apply] using vanish (ord u)
  obtain ⟨H,tests⟩ := finiteFibre_reductionTests eqs
  exact ⟨H,fun k l _ _ _ _ φ ψ same finite ↦ chart l ψ ▸
    tests k l φ ψ same (chart k φ ▸ finite)⟩

/-- The constant is absolute, while the tests belong to the undecided
coefficient ring. Finiteness in characteristic zero gives uniformly few
geometric lines in every specialization preserving their vanishing pattern. -/
theorem surfaceLines_reductionTests :
    ∃ C > (0:ℝ), ∀ (R : Type) [CommRing R] (F : Poly R 4),
      ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field l] [IsAlgClosed l]
        (φ : R →+* k) (ψ : R →+* l), (∀ a ∈ H, φ a = 0 ↔ ψ a = 0) →
        (map φ F).IsHomogeneous 3 → (map ψ F).totalDegree ≤ 3 →
        (surfaceLines (map φ F)).Finite → CardBound (surfaceLines (map ψ F)) C := by
  let E := Fin 2 ⊕ Fin 2 ≃ Fin 4
  have inhabited : Nonempty E := ⟨finSumFinEquiv⟩
  obtain ⟨D,hD,count⟩ := finiteConstructible_card (4+16+1) 4
  refine ⟨Fintype.card E*D,mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (zero_lt_one.trans_le hD),?_⟩
  intro R _ F
  choose H tests using lineChart_reductionTests F
  refine ⟨Finset.univ.biUnion H,?_⟩
  intro k l _ _ _ _ _ φ ψ same hom degree finite
  let V (e : E) (w : Vec l 4) := LinearMap.range (chartSectionMap e w)
  let L (e : E) := V e '' (lineChart e (map ψ F)).carrier
  have each (e : E) : CardBound (L e) D := by
    let src (w : Vec k 4) := LinearMap.range (chartSectionMap e w)
    have inj : Function.Injective src := fun a b eq ↦ chartSection_injective e (by
      rw [← chartSectionMap_range,← chartSectionMap_range]; exact congrArg SetLike.coe eq)
    have fin := finite.of_injOn (f := src) (fun w hw ↦ (lineChart_mem e hom w).mp hw) inj.injOn
    have special := tests e k l φ ψ (fun a ha ↦ same a (Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ e,ha⟩)) fin
    have bound := count l _ (Chart.complexity_carrier (lineChart_bounded e _ degree)) special
    exact ⟨special.image _,(Nat.cast_le.mpr (Set.ncard_image_le special)).trans bound.2⟩
  apply cardBound_of_finite_cover _ L ?_ each
  intro U hU
  obtain ⟨e,w,span,_⟩ := subspace_frameChart (r := 2) (s := 2) rfl U hU.1
  refine ⟨e,w,(lineChart_grid ..).mpr (fun u ↦ hU.2 _ ?_),span.symm⟩
  rw [span]
  exact LinearMap.mem_range_self _ _

end DimensionGrowth
