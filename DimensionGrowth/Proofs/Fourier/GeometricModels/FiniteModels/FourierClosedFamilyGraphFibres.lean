/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedGraphCartesian
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedSpecialBoundary

/-! A signed graph section built directly from the equations over a coefficient
algebra and their specialization. Closed fibres of arbitrary dimension are allowed. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology MvPolynomial
namespace DimensionGrowth.Fourier
open ConstructiblePhaseModel KummerSign
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 50000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A] {n : ℕ}
    (φ : A →ₐ[k] Alg k) (I : Ideal (Poly A n)) (F H : Poly A n)
local notation "Ω" => Alg k
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "sub" => MvPolynomial.map (σ:=Fin n) φ.toRingHom
local notation "Iφ" => I.map (sub)
local notation "S" => zeroLocus Ω (Iφ)
local notation "D" => fourierComponentRing (S)
local notation "R" => Poly A n ⧸ I
local notation "π" => (sp (Ideal.Quotient.mk I)) ≫ Spec.algebraMap A (Poly A n)
local notation "p" => sp φ.toRingHom
local notation "Ωpt" => 𝟙 (Spec (.of Ω))
local notation "cx" => zeroLocus_complexity (Iφ)
local notation "modl" F:arg pt:arg => polynomialConstructibleModel (k:=k) (S) ((sub) F) (cx) pt
/-- Specializing a closed affine family with geometrically reduced fibre
produces the full original graph datum. The fibre scheme, both functions,
its projection to the parameter, and the Kummer chart are constructed from
the equations, without a cartesian presentation hypothesis. -/
def closedFamily_signedGraphSection [Nontrivial (Poly A n ⧸ I)]
    (red : (I.map (MvPolynomial.map (σ:=Fin n) φ.toRingHom)).IsRadical)
    (pt : (zeroLocus (Alg k) (I.map (MvPolynomial.map (σ:=Fin n) φ.toRingHom))).Nonempty)
    (nz : ∀ x ∈ zeroLocus (Alg k) (I.map (MvPolynomial.map (σ:=Fin n) φ.toRingHom)), MvPolynomial.eval x (MvPolynomial.map φ.toRingHom H) ≠ 0) :
    SignedGraphSection (k:=k) (Ideal.Quotient.mk I F) (Ideal.Quotient.mk I H) (π) (p) (Ωpt)
      (modl F pt) (modl H pt) nz := by
  let J := vanishingIdeal Ω (S)
  have eqn : J = (Iφ) := (vanishingIdeal_zeroLocus_eq_radical (Iφ)).trans red.radical
  have closed : zeroLocus Ω J = (S) := eqn ▸ rfl
  let a := closedSectionRingMap (sub) I J eqn
  let q : Spec (.of (D)) ⟶ Spec (.of Ω) := Spec.algebraMap Ω (D)
  have ambient := (isPullback_SpecMap_of_isPushout _ _ _ _ (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map φ.toRingHom (Fin n))).flip
  have hq : (sp (Ideal.Quotient.mk J)) ≫ Spec.algebraMap Ω (Poly Ω n) = q := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [←Spec.map_comp]
    rfl
  have sq : IsPullback (sp a) q (π) (p) := by
    rw [←hq]
    exact (closedSectionRingMap_cartesian (sub) I J eqn).paste_vert ambient
  have : LocallyOfFiniteType q := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType Ω (D)))
  have : IsSeparated q := by dsimp [q]; infer_instance
  refine signedGraphSection_of_closedCoordinates (k:=k) (modl F pt) (modl H pt) closed nz (π) (p) (Ωpt) q
    (Category.comp_id q) a sq ?_ _ _ rfl rfl
  intro c
  change Ideal.Quotient.mk J ((sub) (C (algebraMap k A c))) = Ideal.Quotient.mk J (C (algebraMap k Ω c))
  rw [MvPolynomial.map_C]
  exact congrArg (fun y : Ω ↦ Ideal.Quotient.mk J (C y)) (φ.commutes c)

end DimensionGrowth.Fourier

