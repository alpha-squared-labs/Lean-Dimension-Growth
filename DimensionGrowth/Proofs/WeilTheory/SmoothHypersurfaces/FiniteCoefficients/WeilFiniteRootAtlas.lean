/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootTransition
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootFamily
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseChartImage

/-! The finite-root chart in the biprojective ambient in ordinary
polynomial coordinates, with its genuine transition on D(z). -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (R : Type) [CommRing R] (m : ℕ)
local notation "S₀" => Spec (CommRingCat.of R)
local notation "P₀" => projectiveSpaceOver (m+1) (S₀)
local notation "W₀" => projectiveSpaceOver 1 (P₀)
local notation "A₀" => Poly R (m+2)
local notation "T₀" => Poly R (m+1)

/-- In the flattened chart root is coordinate zero and spatial variables
are the subsequent coordinates, with the boundary coordinate at one. -/
def finiteRootFlatten : Poly (T₀) 1 ≃+* (A₀) :=
  let e : Poly (T₀) 1 ≃+* Polynomial (T₀) := (uniqueAlgEquiv (T₀) (Fin 1)).toRingEquiv
  let h : (A₀) ≃+* Polynomial (T₀) := (finSuccEquiv R (m+1)).toRingEquiv
  e.trans h.symm

theorem finiteRootFlatten_X (i : Fin 1) : finiteRootFlatten R m (X i) = X 0 := by
  apply (finSuccEquiv R (m+1)).injective
  change finSuccEquiv R (m+1) ((finSuccEquiv R (m+1)).symm _) = _
  rw [AlgEquiv.apply_symm_apply,finSuccEquiv_X_zero]
  simp [uniqueAlgEquiv]

theorem finiteRootFlatten_C (F : T₀) : finiteRootFlatten R m (C F) = rename Fin.succ F := by
  apply (finSuccEquiv R (m+1)).injective
  change finSuccEquiv R (m+1) ((finSuccEquiv R (m+1)).symm _) = _
  rw [AlgEquiv.apply_symm_apply]
  change uniqueAlgEquiv (T₀) (Fin 1) (algebraMap (T₀) _ F) = _
  rw [AlgEquiv.commutes]
  have h : (finSuccEquiv R (m+1)).toRingHom.comp (rename Fin.succ).toRingHom = Polynomial.C := by
    ext <;> simp [finSuccEquiv_apply]
  exact (DFunLike.congr_fun h F).symm

abbrev finiteRootSpatialChart (a : Fin (m+1)) : Spec (.of (A₀)) ⟶ W₀ :=
  Spec.map (CommRingCat.ofHom (finiteRootFlatten R m).toRingHom) ≫ biprojectiveChart R (m+1) a.succ 0

instance isOpenImmersionFiniteRootSpatialChart (a : Fin (m+1)) : IsOpenImmersion (finiteRootSpatialChart R m a) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (finiteRootFlatten R m).toRingHom)) :=
    inferInstanceAs (IsIso (Scheme.Spec.mapIso (finiteRootFlatten R m).toCommRingCatIso.op).hom)
  unfold finiteRootSpatialChart
  infer_instance

local notation "z₀" => (X (Fin.succ (0:Fin (m+1))) : A₀)
local notation "L₀" => Localization.Away (z₀)
local notation "π₀" => algebraMap (A₀) (L₀)
local notation "base₀" => (π₀).comp C
local notation "x₀" => (fun i : Fin m ↦ (π₀) (X i.succ.succ))
local notation "y₀" => (π₀) (X 0)

def finiteRootOverlapUnit : (L₀)ˣ := (IsLocalization.Away.algebraMap_isUnit (S:=L₀) (z₀)).unit

def finiteRootOverlapMap (a : Fin (m+1)) : Poly (T₀) 1 →+* (L₀) :=
  finiteRootTestMap (base₀) ((finiteRootOverlapUnit R m)⁻¹ • a.insertNth 1 (x₀)) (y₀)

theorem finiteRootOverlap_commute (a : Fin (m+1)) :
    Spec.map (CommRingCat.ofHom (finiteRootOverlapMap R m a)) ≫ biprojectiveChart R (m+1) 0 0 =
    Spec.map (CommRingCat.ofHom (π₀)) ≫ finiteRootSpatialChart R m a := by
  let u := finiteRootOverlapUnit R m
  have spatial : (eval₂Hom (base₀) (Fin.cons (u:L₀) (x₀))) = (π₀).comp (rename Fin.succ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro j; cases j using Fin.cases <;> simp [u,finiteRootOverlapUnit]
  have combine : finiteRootTestMap (base₀) (Fin.cons (u:L₀) (x₀)) (y₀) = (π₀).comp (finiteRootFlatten R m).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro f; simp [finiteRootTestMap,finiteRootFlatten_C]; exact DFunLike.congr_fun spatial f
    · intro j; simp [finiteRootTestMap,finiteRootFlatten_X]
  unfold finiteRootSpatialChart
  conv_rhs => rw [← Category.assoc,←Spec.map_comp]
  have eq := (finiteRootPivotChange (base₀) a u (x₀) (y₀)).symm
  rw [combine] at eq
  exact eq

end DimensionGrowth.WeilDeformation
