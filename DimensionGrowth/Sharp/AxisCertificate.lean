/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneRuppertCertificate
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectivePlaneBertini
import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.ProjectedIntegralEquation
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.AffinePlaneBezout
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.GenericHyperplaneMarkedPoint
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedTernary
import Mathlib.Tactic

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryFrameSpecialization
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeAffineLines
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints

import all DimensionGrowth.Sharp.FrameCertificate
public import DimensionGrowth.Sharp.GenericAxis

/-! The certificate is required to pass at the specified frame. -/
public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth.SharpPlane
open SharpFrame

private theorem reflectIrreducible {k l : Type} [Field k] [Field l] {n : ℕ} (φ : k →+* l) {G : Poly k n} (h : Irreducible (map φ G)) :
    Irreducible G := by
  have reflect (A : Poly k n) (u : IsUnit (map φ A)) : IsUnit A := by
    obtain ⟨c,d⟩ := isUnit_iff_totalDegree_of_isReduced.mp u
    apply isUnit_iff_totalDegree_of_isReduced.mpr
    exact ⟨isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ φ.injective).mp (by simpa only [coeff_map] using c.ne_zero)),
      by simpa only [totalDegree,support_map_of_injective _ φ.injective] using d⟩
  refine ⟨fun u ↦ h.not_isUnit (u.map (map φ)),?_⟩
  rintro A B rfl
  exact (h.isUnit_or_isUnit (map_mul (map φ) A B)).imp (reflect A) (reflect B)


theorem certificateAt {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {n d : ℕ} (F : Poly k n) (hom : F.IsHomogeneous d) (nf : F ≠ 0) (degree : 2 ≤ d)
    (M₀ : Fin 3 → Vec k n) (hit₀ : Irreducible (restricted F M₀)) :
    ∃ A : Poly k (3*n), eval (ternaryFrameEntries M₀) A ≠ 0 ∧ A.totalDegree ≤ ((d+1)*d+1)*d ∧
      ∀ M : Fin 3 → Vec k n, eval (ternaryFrameEntries M) A ≠ 0 →
        Irreducible (restricted F M) := by
  obtain ⟨t,rfl⟩ : ∃ t, d=t+1 := ⟨d-1,by omega⟩
  let G (v : Vec k (3*n)) := linearPullback (ternaryFrameMap (matrixOfEntries v)) F
  have reconstruct (M : Fin 3 → Vec k n) : matrixOfEntries (ternaryFrameEntries M) = M := by
    funext i j; simp only [matrixOfEntries, ternaryFrameEntries, Equiv.symm_apply_apply]
  let W := ternaryFrameEntries M₀
  have good : Irreducible (G W) := by
    dsimp only [G,W]
    rw [reconstruct,←restricted_eq_linearPullback]
    exact hit₀
  obtain ⟨U, spaceDegree, coeffDegree, spec⟩ := frameFamily F
  have hG (w) : (G w).IsHomogeneous (t+1) := homogeneous_linearPullback _ hom
  have chartDegree := firstChart_degree_of_irreducible (hG W) good degree
  have chartIrr := firstChart_irreducible (hG W) good (by omega) chartDegree
  have fdeg := hom.totalDegree nf
  rw [fdeg] at spaceDegree coeffDegree
  obtain ⟨A, hit, cap, keep⟩ := planeRuppert_familyCertificate U t (t+1) spaceDegree coeffDegree W
    (spec W ▸ chartIrr) (spec W ▸ chartDegree)
  refine ⟨A, hit, cap, fun M hm ↦ ?_⟩
  let w := ternaryFrameEntries M
  have hw : eval w A ≠ 0 := hm
  obtain ⟨ir, full⟩ := keep w hw
  rw [spec] at ir full
  have recover := (homogenized_firstChart (hG w)).2
  change (firstChart 1 (G w)).totalDegree = t+1 at full
  rw [←full] at recover
  have integral : Irreducible (G w) := recover ▸ homogenized_irreducible ir
  dsimp only [G,w] at integral
  rw [reconstruct] at integral
  rwa [restricted_eq_linearPullback]


theorem axisTest {k : Type} [Field k] [CharZero k] {n d : ℕ} {F : Poly k n}
    (geo : geoForm d F) (hd : 2 ≤ d) (x y : Vec k n) (on : eval x F = 0) (out : eval y F ≠ 0)
    (sm : gradientAt F x ≠ 0) :
    let L := FractionRing (Poly k n)
    let ι := algebraMap (Poly k n) L
    let j := ι.comp C
    let φ := (algebraMap L (Alg L)).comp j
    ∃ P : Poly (Alg L) n, P ≠ 0 ∧ P.totalDegree ≤ ((d+1)*d+1)*d ∧
      ∀ z : Vec k n, eval (φ ∘ z) P ≠ 0 → geoForm d (restricted F ![z,x,y]) := by
  intro L ι j φ
  let ρ := algebraMap L (Alg L)
  let z := fun i ↦ ι (X i)
  let M : Fin 3 → Vec L n := ![z,j ∘ x,j ∘ y]
  let g := MvPolynomial.map j F
  let G := MvPolynomial.map φ F
  have ir := reflectIrreducible (algebraMap k (Alg k)) geo.2
  have witness : Irreducible (geometric (linearPullback (ternaryFrameMap M) g)) :=
    (genericAxis geo.1 ir (by omega) x y on out sm).2
  have irrG : Irreducible (restricted G ![ρ ∘ z,φ ∘ x,φ ∘ y]) := by
    rw [←restricted_eq_linearPullback,geometric,restricted_map] at witness
    have eq : (fun i ↦ ρ ∘ M i) = ![ρ ∘ z,φ ∘ x,φ ∘ y] := by funext i; fin_cases i <;> rfl
    rw [←eq]
    have gG : MvPolynomial.map ρ g = G := MvPolynomial.map_map _ _ _
    rw [←gG]
    exact witness
  have nz : G ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective φ φ.injective)).mpr ir.ne_zero
  obtain ⟨A,hit,deg,test⟩ := certificateAt G (geo.1.map φ) nz hd _ irrG
  let P := firstColumnSlice A (φ ∘ x) (φ ∘ y)
  have np : P ≠ 0 := by
    intro h
    apply hit
    rw [←firstColumnSlice_eval]
    change eval (ρ ∘ z) P = 0
    rw [h,map_zero]
  refine ⟨P,np,(firstColumnSlice_degree ..).trans deg,?_⟩
  intro w hw
  refine ⟨by rw [restricted_eq_linearPullback]; exact homogeneous_linearPullback _ geo.1,?_⟩
  apply geometric_irreducible_of_fieldExtension j
  rw [geometric,MvPolynomial.map_map,restricted_map]
  apply test
  have eq : (fun i ↦ φ ∘ (![w,x,y] i)) = ![φ ∘ w,φ ∘ x,φ ∘ y] := by funext i; fin_cases i <;> rfl
  rw [show (algebraMap L (Alg L)).comp j = φ from rfl,eq,←firstColumnSlice_eval]
  exact hw

end DimensionGrowth.SharpPlane
