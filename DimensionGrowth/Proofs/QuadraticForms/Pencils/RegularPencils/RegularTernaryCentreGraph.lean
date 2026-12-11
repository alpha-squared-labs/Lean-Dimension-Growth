/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreChart
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalRanks
import TauCeti.RingTheory.FiniteType.PointSeparation

/-! The reduced closure of a graph of regular functions on a principal
open recovers the original affine algebra after inverting its mask. -/
@[expose] public noncomputable section
open AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.RegularTernaryCentre
open FourierConstructibleCurve
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {n q : ℕ} (D : Poly K n)
local notation "R" => Localization.Away D
local notation "inc" => algebraMap (Poly K n) (R)
variable (s : Fin q → Localization.Away D)
abbrev chartGraphCoordinates := Fin.append (fun j : Fin n ↦ (inc) (X j)) s
local notation "x" => chartGraphCoordinates D s
abbrev chartGraphPoints := Set.range (fun g : (R) →ₐ[K] K ↦ g ∘ (x))
local notation "G" => chartGraphPoints D s
local notation "J" => vanishingIdeal K (G)
local notation "A" => fourierComponentRing (G)
local notation "mk" => Ideal.Quotient.mk (J)
local notation "D₁" => rename (Fin.castAdd q) D
local notation "g₀" => (mk) (D₁)
local notation "L" => Localization.Away (g₀)
local notation "j" => algebraMap (A) (L)

omit [IsAlgClosed K] in
private theorem chartGraph_eval (h : (R) →ₐ[K] K) (P : Poly K (n+q)) :
    h (aeval (x) P) = eval (h ∘ (x)) P := by
  rw [← AlgHom.comp_apply,comp_aeval,aeval_eq_eval]
  rfl

omit [IsAlgClosed K] in
private theorem chartGraph_mask : aeval (x) (D₁) = (inc) D := by
  rw [aeval_rename]
  have eq : (aeval ((x) ∘ Fin.castAdd q) : Poly K n →ₐ[K] (R)) = Algebra.algHom K _ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    exact Fin.append_left _ _ _
  exact DFunLike.congr_fun eq D

private def graphEvaluation : (A) →ₐ[K] (R) :=
  Ideal.Quotient.liftₐ (J) (aeval (x)) fun P hP ↦ by
    apply TauCeti.eq_of_forall_algHom_apply_eq (k:=K) (K:=K)
    intro h
    rw [chartGraph_eval,map_zero]
    exact hP _ ⟨h,rfl⟩

private theorem graphEvaluation_injective : Function.Injective (graphEvaluation D s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective z
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rintro _ ⟨h,rfl⟩
  change eval (h ∘ (x)) P = 0
  rw [← chartGraph_eval, show aeval (x) P = 0 from hz, map_zero]

private def localizedGraphEvaluation : (L) →ₐ[K] (R) :=
  IsLocalization.Away.liftAlgHom (g₀) (f := graphEvaluation D s)
    (by change IsUnit (aeval (x) (D₁)); rw [chartGraph_mask]; exact IsLocalization.Away.algebraMap_isUnit («S» := R) D)

private theorem localizedGraphEvaluation_mk (P : Poly K (n+q)) :
    localizedGraphEvaluation D s ((j) ((mk) P)) = aeval (x) P := by
  simp only [localizedGraphEvaluation, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

private def graphProjection : (R) →ₐ[K] (L) :=
  let b := ((Algebra.algHom K (A) (L)).comp (Ideal.Quotient.mkₐ K (J))).comp (rename (Fin.castAdd q))
  IsLocalization.Away.liftAlgHom D (f := b) (IsLocalization.Away.algebraMap_isUnit («S» := L) (g₀))

/-- The projection of the graph is an algebra isomorphism on the entire
principal locus. Only the restrictions of the functions to this locus enter. -/
@[no_expose] def chartGraphLocalizationEquiv : (L) ≃ₐ[K] (R) := by
  let f := localizedGraphEvaluation D s
  have inj : Function.Injective f := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (g₀)) f.toRingHom).mpr
    intro a b
    refine ⟨fun h ↦ congrArg f h, fun h ↦ ?_⟩
    have reduce (z : A) : f ((j) z) = graphEvaluation D s z := by
      obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective z
      exact localizedGraphEvaluation_mk D s P
    exact congrArg (j) (graphEvaluation_injective D s ((reduce a).symm.trans (h.trans (reduce b))))
  have left : f.comp (graphProjection D s) = AlgHom.id K (R) := by
    apply IsLocalization.algHom_ext (Submonoid.powers D)
    apply MvPolynomial.algHom_ext
    intro i
    change f (graphProjection D s ((inc) (X i))) = (inc) (X i)
    rw [graphProjection,IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
    change localizedGraphEvaluation D s ((j) ((mk) (rename (Fin.castAdd q) (X i)))) = _
    rw [localizedGraphEvaluation_mk,rename_X,aeval_X]
    exact Fin.append_left _ _ _
  exact AlgEquiv.ofBijective f ⟨inj,fun z ↦ ⟨graphProjection D s z,DFunLike.congr_fun left z⟩⟩

/-- The isomorphism evaluates every polynomial in all of the graph coordinates. -/
theorem chartGraphLocalizationEquiv_mk (P : Poly K (n+q)) :
    chartGraphLocalizationEquiv D s ((j) ((mk) P)) = aeval (x) P :=
  localizedGraphEvaluation_mk D s P

/-- Inside the reduced closure the original graph is exactly the principal open. -/
theorem chartGraph_principal (z : zeroLocus K (J)) :
    z.val ∈ (G) ↔ eval z.val (D₁) ≠ 0 := by
  constructor
  · rintro ⟨h,eq⟩
    rw [← eq,←chartGraph_eval,chartGraph_mask]
    exact ((IsLocalization.Away.algebraMap_isUnit («S» := R) D).map h).ne_zero
  · intro nz
    let e := evaluation (G) z
    let h : (L) →ₐ[K] K := IsLocalization.Away.liftAlgHom (g₀) (f := e) (isUnit_iff_ne_zero.mpr nz) (S := L)
    let t := chartGraphLocalizationEquiv D s
    refine ⟨h.comp t.symm.toAlgHom,funext fun i ↦ ?_⟩
    change h (t.symm ((x) i)) = _
    have coord : t ((j) ((mk) (X i))) = (x) i := (chartGraphLocalizationEquiv_mk D s _).trans (aeval_X _ _)
    rw [← coord, t.symm_apply_apply]
    simp only [h,IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
    exact eval_X ..

end DimensionGrowth.RegularTernaryCentre
