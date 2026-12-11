/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularPhaseCover
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierComponentCurveCohomology
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptCartesian

/-! The full additive torsor on the original determinant localization.
The marked polynomial on sD=1 restricts to N/D on this very chart. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.RatioLeray
open SixRegular
attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000

variable {K : Type} [Field K] [IsAlgClosed K] (P : Pencil K 6) (ν : Vec K 6) (l : Vec K 2)
local notation "D₀" => (pencilPolynomial P).det
local notation "N₀" => pencilNumerator P ν l
local notation "S₀" => Localization.Away (D₀)
local notation "I₀" => vanishingIdeal K (inverseDetSurface P)
local notation "A₀" => Poly K 3 ⧸ (I₀)
local notation "π" => Ideal.Quotient.mk (I₀)

private theorem chartEmbedding (reg : P.regular) :
    ∃ φ : (S₀) →+* (A₀), Function.Injective φ ∧
      φ (chartFraction (D₀) (N₀)) = (π) (regularPhasePolynomial P ν l) := by
  let g := (π).comp (rename Fin.succ : Poly K 2 →ₐ[K] Poly K 3).toRingHom
  have iden : g (D₀) * (π) (X 0) = 1 := by
    have h : (π) (inverseDetEquation P) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (le_vanishingIdeal_zeroLocus _ (Ideal.mem_span_singleton_self (inverseDetEquation P)))
    change (π) (rename Fin.succ (D₀)) * (π) (X 0) = 1
    simpa only [inverseDetEquation,map_sub,map_mul,map_one,sub_eq_zero] using h
  have un : IsUnit (g (D₀)) := isUnit_iff_exists_inv.mpr ⟨_,iden⟩
  let φ := IsLocalization.Away.lift (S:=S₀) (D₀) un
  have applyPoly (H : Poly K 2) : φ (algebraMap _ (S₀) H) = g H := IsLocalization.Away.lift_eq (D₀) un H
  have ginj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro H zero
    have van := Ideal.Quotient.eq_zero_iff_mem.mp (show (π) (rename Fin.succ H) = 0 from zero)
    apply (mul_eq_zero.mp (show (D₀) * H = 0 from ?_)).resolve_left (determinant_nonzero P reg)
    apply MvPolynomial.funext
    intro x
    rw [map_mul,map_zero]
    by_cases hx : (P.matrix x).det = 0
    · rw [determinant_eval,hx,zero_mul]
    · let z : Vec K 3 := Fin.cons (P.matrix x).det⁻¹ x
      have hz : z ∈ inverseDetSurface P := (inverseDetSurface_phase P ν l x _).1.mpr ⟨hx,rfl⟩
      have h : eval z (rename Fin.succ H) = 0 := van z hz
      rw [eval_rename,show z ∘ Fin.succ = x from funext (fun i ↦ Fin.cons_succ ..)] at h
      rw [h,mul_zero]
  have inj : Function.Injective φ := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (D₀)) φ).mpr
    intro a b
    exact ⟨congrArg φ, fun h ↦ congrArg (algebraMap _ (S₀)) (ginj ((applyPoly a).symm.trans (h.trans (applyPoly b))))⟩
  refine ⟨φ,inj,un.mul_left_cancel ?_⟩
  rw [←applyPoly (D₀),←map_mul,chartFraction_equation,applyPoly,applyPoly,regularPhasePolynomial,map_mul]
  change g (N₀) = g (D₀) * (g (N₀) * (π) (X 0))
  rw [mul_left_comm,iden,mul_one]

/-- A nonconstant regular pencil phase makes its entire q-sheeted
Artin–Schreier torsor integral on D(D), uniformly for all finite fields
of sufficiently large characteristic. -/
theorem determinantUnitScalar_additiveCoverIntegral :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2), P.regular →
      (¬ ∃ c, ∀ t, (P.matrix t).det ≠ 0 → pencilPhase P ν l t = c) →
      IsDomain (ArtinSchreierTwist.Cover k (chartFraction (pencilPolynomial P).det (pencilNumerator P ν l))) := by
  obtain ⟨p₀,all⟩ := regularPhase_quadraticCover
  refine ⟨p₀, fun k _ _ large P ν l reg nonconstant ↦ ?_⟩
  let _ : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  let _ : CharP (Alg k) (ringChar k) := (Algebra.charP_iff k (Alg k) _).mp (ringChar.charP k)
  have irr := all (Alg k) (ringChar k) large P reg ν l nonconstant
  let I := vanishingIdeal (Alg k) (inverseDetSurface P)
  let A := Poly (Alg k) 3 ⧸ I
  let _ : I.IsPrime := (inverseDetSurface_geometry P reg).2.2.1
  let _ : IsDomain A := inferInstanceAs (IsDomain (Poly _ 3 ⧸ I))
  let F := FractionRing A
  let _ : Algebra (Alg k) F := OreLocalization.instAlgebra
  let S := Localization.Away (pencilPolynomial P).det
  let _ : IsDomain S := Localization.Away.isDomain (determinant_nonzero P reg)
  obtain ⟨φ,inj,hr⟩ := chartEmbedding P ν l reg
  exact irr.integralCover F F (by simp) S ((algebraMap A F).comp φ) ((IsFractionRing.injective A F).comp inj) _
    (by rw [RingHom.comp_apply,hr]; rfl)

end DimensionGrowth.RatioLeray
