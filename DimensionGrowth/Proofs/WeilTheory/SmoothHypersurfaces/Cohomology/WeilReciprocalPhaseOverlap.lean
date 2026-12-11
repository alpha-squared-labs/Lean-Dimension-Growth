/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootOverlapIdeal
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseTorusOverlap

/-! On the reciprocal root chart the transition to the original affine
Artin–Schreier equation inverts both marked coordinates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {R B : Type} [CommRing R] [CommRing B] {m : ℕ}
local notation "B₀" => Poly R m
local notation "A₂" => Poly (B₀) 2
local notation "P₀" => projectiveSpaceOver (m+1) (Spec (.of R))
local notation "T₀" => Poly R (m+1)

private theorem rootPivotChange (φ : R →+* B) (a : Fin (m+1)) (x : Vec B (m+1)) (w : Bˣ) :
    Spec.map (CommRingCat.ofHom (finiteRootTestMap φ x (w:B))) ≫ biprojectiveChart R (m+1) a.succ 1 =
      Spec.map (CommRingCat.ofHom (finiteRootTestMap φ x (↑w⁻¹:B))) ≫ biprojectiveChart R (m+1) a.succ 0 := by
  let p := affineProjectiveCoordinates (m+1) a.succ (finSuccAboveEquiv a.succ) R
  let h (t : B) := affineCoordinatesOfValues (eval₂Hom φ x) (fun _ : Fin 1 ↦ t) ≫ AffineSpace.map (Fin 1) p
  change h w ≫ _ = h (↑w⁻¹:B) ≫ _
  have base (t : B) : h t ≫ (AffineSpace (Fin 1) (P₀) ↘ (P₀)) = Spec.map (CommRingCat.ofHom (eval₂Hom φ x)) ≫ p := by
    dsimp only [h]
    rw [Category.assoc,AffineSpace.map_over,← Category.assoc,affineCoordinatesOfValues_over]
  let γ := (Scheme.ΓSpecIso (.of B)).inv.hom
  apply projectiveChangePivot 1 (finSuccAboveEquiv 1) 0 (finSuccAboveEquiv 0) _ _ ((base _).trans (base _).symm)
    (Units.map γ.toMonoidHom w)
  have coord (t : B) (j : Fin 1) : (h t).appTop (AffineSpace.coord (P₀) j) = γ t := by
    change (affineCoordinatesOfValues _ _ ≫ _).appTop _ = _
    rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,AffineSpace.map_appTop_coord,affineCoordinatesOfValues_coord]
  intro j
  fin_cases j <;> simp [normalizedProjectiveVector, coord, ← map_mul]

/-- Simultaneous change from the two reciprocal pivots to the original
finite pivots, over any ring in which both marked coordinates are units. -/
theorem reciprocalPivotChange (φ : R →+* B) (a : Fin (m+1)) (z w : Bˣ) (x : Vec B m) :
    Spec.map (CommRingCat.ofHom (finiteRootTestMap φ (Fin.cons (z:B) x) (w:B))) ≫ biprojectiveChart R (m+1) a.succ 1 =
    Spec.map (CommRingCat.ofHom (finiteRootTestMap φ (z⁻¹ • a.insertNth 1 x) (↑w⁻¹:B))) ≫ biprojectiveChart R (m+1) 0 0 :=
  (rootPivotChange φ a _ w).trans (finiteRootPivotChange φ a z x _)

theorem phasePlaneEquiv_constants (r : R) :
    phasePlaneEquiv R m 0 (C (C r)) = C (C r) := by
  apply (nestedPlane R m).injective
  change (nestedPlane R m) ((nestedPlane R m).symm _) = _
  rw [RingEquiv.apply_symm_apply]
  simp [nestedPlane,nestedProduct,asUnivariate,Polynomial.mapEquiv,uniqueAlgEquiv,finSuccEquiv'_C]

theorem phasePlaneEquiv_spatial (j : Fin m) :
    phasePlaneEquiv R m 0 (C (X j.succ)) = C (X j) := by
  apply (nestedPlane R m).injective
  change (nestedPlane R m) ((nestedPlane R m).symm _) = _
  rw [RingEquiv.apply_symm_apply]
  have h : finSuccEquiv' R (0 : Fin (m+1)) (X j.succ) = Polynomial.C (X j) := finSuccEquiv'_X_succAbove 0 j
  simp [nestedPlane,nestedProduct,asUnivariate,Polynomial.mapEquiv,uniqueAlgEquiv,h,finSuccEquiv'_C]

/-- The chart expression of the homogeneous spatial numerator. The two
plane coordinates are spatial infinity and reciprocal root, respectively. -/
def reciprocalPhaseNumerator (a : Fin (m+1)) (F : T₀) (d : ℕ) : A₂ :=
  eval₂Hom (C.comp C) (Fin.cons (X 0) (a.insertNth 1 (fun j ↦ C (X j)))) (familyNumerator F d)

def reciprocalPhaseEquation (a : Fin (m+1)) (F : T₀) (d q : ℕ) : A₂ :=
  (X 0)^d*(1-(X 1)^q) - reciprocalPhaseNumerator a F d * (X 1)^(q+1)

abbrev phaseCoefficientMap (ρ : A₂ →+* B) : R →+* B := (ρ.comp C).comp C
abbrev phaseOtherCoordinates (ρ : A₂ →+* B) : Vec B m := fun j ↦ ρ (C (X j))

/-- Coordinates on the affine torus expressed in the original finite chart. -/
def reciprocalAffineMap (ρ : A₂ →+* B) (a : Fin (m+1)) (z w : Bˣ) : Poly (T₀) 1 →+* B :=
  finiteRootTestMap (phaseCoefficientMap ρ) (z⁻¹ • a.insertNth 1 (phaseOtherCoordinates ρ)) (↑w⁻¹:B)

theorem reciprocalAffineMap_commutes (ρ : A₂ →+* B) (a : Fin (m+1)) (z w : Bˣ)
    (hz : ρ (X 0) = (z:B)) (hw : ρ (X 1) = (w:B)) :
    Spec.map (CommRingCat.ofHom (reciprocalAffineMap ρ a z w)) ≫ biprojectiveChart R (m+1) 0 0 =
    Spec.map (CommRingCat.ofHom ρ) ≫ phasePlaneChart R m 0 a.succ 1 := by
  let σ := ρ.comp (phasePlaneEquiv R m 0).toRingHom
  have spatial : eval₂Hom (phaseCoefficientMap ρ) (Fin.cons (z:B) (phaseOtherCoordinates ρ)) = σ.comp C := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [σ,phasePlaneEquiv_constants]
    · intro j
      cases j using Fin.cases with
      | zero => simp [σ,(phasePlaneEquiv_marks R m 0).1,hz]
      | succ j => simp [σ,phasePlaneEquiv_spatial]
  have both : finiteRootTestMap (phaseCoefficientMap ρ) (Fin.cons (z:B) (phaseOtherCoordinates ρ)) (w:B) = σ := by
    apply MvPolynomial.ringHom_ext
    · intro f; simp only [finiteRootTestMap,eval₂Hom_C]; exact DFunLike.congr_fun spatial f
    · intro j; obtain rfl := Subsingleton.elim j 0; simp [finiteRootTestMap,σ,(phasePlaneEquiv_marks R m 0).2,hw]
  unfold phasePlaneChart
  conv_rhs => rw [←Category.assoc,←Spec.map_comp]
  have eq := (reciprocalPivotChange (phaseCoefficientMap ρ) a z w (phaseOtherCoordinates ρ)).symm
  rwa [both] at eq

private theorem numeratorOnChart (ρ : A₂ →+* B) (a : Fin (m+1)) (z : Bˣ)
    (hz : ρ (X 0) = (z:B)) (F : T₀) (d : ℕ) (deg : F.totalDegree ≤ d) :
    ρ (reciprocalPhaseNumerator a F d) = (z:B)^d *
      eval₂ (phaseCoefficientMap ρ) (z⁻¹ • a.insertNth 1 (phaseOtherCoordinates ρ)) F := by
  have e : ρ.comp (eval₂Hom (C.comp C) (Fin.cons (X 0) (a.insertNth 1 (fun j : Fin m ↦ C (X j))))) =
      eval₂Hom (phaseCoefficientMap ρ) (Fin.cons (z:B) (a.insertNth 1 (phaseOtherCoordinates ρ))) := by
    apply MvPolynomial.ringHom_ext
    · simp
    · intro j
      cases j using Fin.cases with
      | zero => simp [hz]
      | succ l => obtain rfl | ⟨l,rfl⟩ := Fin.eq_self_or_eq_succAbove a l <;> simp
  exact (DFunLike.congr_fun e (familyNumerator F d)).trans (familyNumerator_scale _ F d deg z _)

/-- The reciprocal equation differs on the two-dimensional torus from the
original affine phase by the precise unit z^d*w^(q+1). -/
theorem reciprocalPhaseEquation_overlap (ρ : A₂ →+* B) (a : Fin (m+1)) (z w : Bˣ)
    (hz : ρ (X 0) = (z:B)) (hw : ρ (X 1) = (w:B)) (F : T₀) (d q : ℕ) (deg : F.totalDegree ≤ d) :
    ρ (reciprocalPhaseEquation a F d q) = ((z:B)^d*(w:B)^(q+1)) *
      reciprocalAffineMap ρ a z w (finiteRootAffinePolynomial F q) := by
  have value : reciprocalAffineMap ρ a z w (finiteRootAffinePolynomial F q) =
      (↑w⁻¹:B)^(q+1) - (↑w⁻¹:B) - eval₂ (phaseCoefficientMap ρ) (z⁻¹ • a.insertNth 1 (phaseOtherCoordinates ρ)) F := by
    change eval₂ _ _ (X 0^(q+1) - X 0 - C F) = _
    rw [eval₂_sub,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
    rfl
  rw [value,reciprocalPhaseEquation,ρ.map_sub,ρ.map_mul,ρ.map_mul,ρ.map_sub,ρ.map_one,ρ.map_pow,ρ.map_pow,ρ.map_pow,hz,hw,
    numeratorOnChart ρ a z hz F d deg]
  have invpow : (w:B)^(q+1)*(↑w⁻¹:B)^(q+1) = 1 := by rw [←mul_pow]; simp
  have cancel : (w:B)^(q+1)*(↑w⁻¹:B) = (w:B)^q := by simp [pow_succ,mul_assoc]
  linear_combination (norm := ring_nf) -(z:B)^d * invpow + (z:B)^d * cancel

end DimensionGrowth.WeilDeformation
