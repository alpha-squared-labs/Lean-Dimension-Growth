/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.HypersurfaceFrames
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Finite equations for the restriction of a first polar to a Grassmann
chart. For fixed pivot coordinates h, substitution into the chart is
affine linear in its matrix entries. Testing all h in {0,1,2}⁴ detects
the vanishing of a quadratic on the entire section. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped BigOperators Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {r s n : ℕ}

/-- The graph of the chart matrix, parametrized by its pivot coordinates. -/
def chartSectionMap (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s)) :
    Vec k r →ₗ[k] Vec k n where
  toFun h := chartVector e h (h ᵥ* entryMatrix W)
  map_add' u v := by
    funext j
    obtain ⟨j, rfl⟩ := e.surjective j
    cases j <;> simp [chartVector, Matrix.add_vecMul]
  map_smul' a u := by
    funext j
    obtain ⟨j, rfl⟩ := e.surjective j
    cases j <;> simp [chartVector, Matrix.smul_vecMul]

theorem chartSectionMap_range (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s)) :
    (LinearMap.range (chartSectionMap e W) : Set _) = chartSection e W := by
  ext x
  constructor
  · rintro ⟨h, rfl⟩
    exact chartVector_mem e W h
  · intro hx
    refine ⟨x ∘ e ∘ Sum.inl, ?_⟩
    change chartVector e _ _ = x
    rw [show (x ∘ e ∘ Sum.inl) ᵥ* entryMatrix W = x ∘ e ∘ Sum.inr from funext hx]
    exact chartVector_parts e x

/-- An affine chart supplies a fixed finite list of tests for a
homogeneous quadratic, including quadratics of rank at most two. -/
theorem sectionQuadric_tests [CharZero k] (e : Fin r ⊕ Fin s ≃ Fin n)
    (W : Vec k (r*s)) {Q : Poly k n} (hom : Q.IsHomogeneous 2) :
    (∀ y ∈ chartSection e W, eval y Q = 0) ↔
      ∀ u : Fin r → Fin 3, eval (chartSectionMap e W (fun i ↦ ((u i).val : k))) Q = 0 := by
  rw [← chartSectionMap_range]
  constructor
  · exact fun vanish u ↦ vanish _ ⟨_, rfl⟩
  · intro tests y hy
    obtain ⟨h, rfl⟩ := hy
    rw [← eval_linearPullback]
    suffices zero : linearPullback (chartSectionMap e W) Q = 0 by rw [zero, map_zero]
    by_contra nz
    obtain ⟨u, hu⟩ := boundedQuadraticValue _ nz (homogeneous_linearPullback _ hom).totalDegree_le
    exact hu ((eval_linearPullback ..).trans (tests u))

theorem cubicPolar_homogeneous {F : Poly k n} (hom : F.IsHomogeneous 3) (x : Vec k n) :
    (polar F x).IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
  rw [smul_eq_C_mul]
  exact (show (pderiv i F).IsHomogeneous 2 from hom.pderiv).C_mul _

def sectionTestCoords (e : Fin r ⊕ Fin s ≃ Fin n) (h : Vec k r) : Fin n → Poly k (r*s+n) :=
  Sum.elim (C ∘ h) (fun j ↦ ∑ i, C (h i) * X ((finProdFinEquiv (i,j)).castAdd n)) ∘ e.symm

theorem testCoords_value (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s))
    (x : Vec k n) (h : Vec k r) (j : Fin n) :
    eval (Fin.append W x) (sectionTestCoords e h j) = chartSectionMap e W h j := by
  obtain ⟨j, rfl⟩ := e.surjective j
  cases j <;> simp [sectionTestCoords, chartSectionMap, chartVector, Matrix.vecMul, dotProduct, entryMatrix]

theorem testCoords_degree (e : Fin r ⊕ Fin s ≃ Fin n) (h : Vec k r) (j : Fin n) :
    (sectionTestCoords e h j).totalDegree ≤ 1 := by
  obtain ⟨j, rfl⟩ := e.surjective j
  cases j with
  | inl j => simp [sectionTestCoords]
  | inr j =>
    simp only [sectionTestCoords, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    exact totalDegree_finsetSum_le fun _ _ ↦ (totalDegree_mul ..).trans (by simp)

/-- Evaluation of the polar at a section vector with prescribed pivot
coordinates, as a polynomial in the chart and point coordinates. -/
def sectionPolarTest (F : Poly k n) (e : Fin 4 ⊕ Fin s ≃ Fin n) (h : Vec k 4) :
    Poly k (4*s+n) := ∑ i, X (i.natAdd (4*s)) * aeval (sectionTestCoords e h) (pderiv i F)

theorem sectionPolarTest_value (F : Poly k n) (e : Fin 4 ⊕ Fin s ≃ Fin n)
    (h : Vec k 4) (W : Vec k (4*s)) (x : Vec k n) :
    eval (Fin.append W x) (sectionPolarTest F e h) = eval (chartSectionMap e W h) (polar F x) := by
  have comp (f : Poly k n) : eval (Fin.append W x) (aeval (sectionTestCoords e h) f) =
      eval (chartSectionMap e W h) f := by
    change aeval (R := k) (Fin.append W x) (aeval _ f) = _
    rw [comp_aeval_apply]
    simp only [MvPolynomial.aeval_eq_eval]
    exact congrArg (fun y : Vec k n ↦ eval y f) (funext (testCoords_value e W x h))
  simp only [sectionPolarTest, map_sum, map_mul, eval_X, Fin.append_right, polar, smul_eq_C_mul, eval_C, comp]

theorem sectionPolarTest_degree {F : Poly k n} (hd : F.totalDegree ≤ 3)
    (e : Fin 4 ⊕ Fin s ≃ Fin n) (h : Vec k 4) : (sectionPolarTest F e h).totalDegree ≤ 3 := by
  apply totalDegree_finsetSum_le
  intro i _
  have bd := totalDegree_aeval_le (D := 1) (pderiv i F) (fun j _ ↦ testCoords_degree e h j)
  apply (totalDegree_mul ..).trans
  rw [totalDegree_X]
  have := totalDegree_pderiv_le i F
  omega

def quadraticGridPoint {m : ℕ} (u : Fin m → Fin 3) : Vec k m := fun i ↦ ((u i).val : k)

/-- Eighty-one polynomial equations for the vanishing of the restricted
polar, independent of the coefficients of the original cubic. -/
def polarSectionChart (F : Poly k n) (e : Fin 4 ⊕ Fin s ≃ Fin n) : Chart k (4*s+n) :=
  ⟨Finset.univ.toList.map (fun u : Fin 4 → Fin 3 ↦ sectionPolarTest F e (quadraticGridPoint u)), []⟩

theorem polarSectionChart_mem [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (e : Fin 4 ⊕ Fin s ≃ Fin n) (W : Vec k (4*s)) (x : Vec k n) :
    Fin.append W x ∈ (polarSectionChart F e).carrier ↔ ∀ y ∈ chartSection e W, eval y (polar F x) = 0 := by
  rw [sectionQuadric_tests e W (cubicPolar_homogeneous hom x)]
  simp [polarSectionChart, Chart.carrier, sectionPolarTest_value]
  rfl

theorem polarSectionChart_bounded {F : Poly k n} (hd : F.totalDegree ≤ 3)
    (e : Fin 4 ⊕ Fin s ≃ Fin n) : (polarSectionChart F e).bounded (3^4) := by
  refine ⟨by simp [polarSectionChart], ?_⟩
  intro f hf
  obtain ⟨u, rfl⟩ : ∃ u, sectionPolarTest F e (quadraticGridPoint u) = f := by
    simpa [polarSectionChart] using hf
  exact (sectionPolarTest_degree hd e _).trans (by decide)

end DimensionGrowth
