/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveWeightRepresentation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveLinearTraceFormula
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveLinearCoinvariants
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RestrictScalarsRepContinuity
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The compact trace of the actual endomorphism coefficient of a selected
weight over a finite extension of the adic coefficient field. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped Classical

variable (B : BigEtaleSite.{0}) (U : B.Scheme) (ℓ : ℕ)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B U.obj U.property)
    (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian U.obj] [Fact ℓ.Prime] [ConnectedSpace U.obj]
  {k : Type} [Field k] [Fintype k] (f : U.obj ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
  [IsAffine U.obj]
  (j : CompactificationOf (Over.mk f)) (kbar : Type) [Field kbar] [Algebra k kbar]
  [IsAlgClosure k kbar]
  [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap k kbar))))]
  (p n : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ n)

local notation "Γ" x:arg => EtaleFundamentalGroup U.obj x
local notation "Fr" x:arg y:arg => geometricFrobeniusFamily f x y
local notation "radius" y:arg a:arg => ((p ^ n : ℕ) : ℝ) ^ (((residueDegree f (y).val : ℤ) * (a) : ℝ) / 2)

omit [IsAffine U.obj] in
/-- The scalar identity gives the Tate eigenvalue on the E-linear compact H²
of End of every positive-rank continuous finite-coefficient-field system. -/
theorem curveCoefficientEnd_tateRoot (hℓp : ℓ ≠ p) (x : GeometricPoint U.obj)
    (E : Type) [Field E] [Algebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] {d : ℕ}
    (b : Module.Basis (Fin d) ℚ_[ℓ] E) {s : ℕ} (rank : 0 < s) (σ : Γ x →* GL (Fin s) E)
    (ct : Continuous (restrictScalarsRep b (kroneckerRepresentation (contragredient σ) σ))) :
    let C := restrictScalarsRepCoefficientSheaf B U x b (kroneckerRepresentation (contragredient σ) σ) ct
    letI := C.rationalCohomologyModule f j kbar 2 E
    Module.End.HasEigenvalue (C.rationalGeometricCompactlySupportedFrobenius f j kbar 2 E p n hcard)
      (Fintype.card k : E) := by
  intro C
  let := C.rationalCohomologyModule f j kbar 2 E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] E).injective
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  have : CharP kbar p := charP_of_injective_algebraMap (algebraMap k kbar).injective p
  obtain ⟨φ,hφ⟩ := exists_etaleFundamentalGroupMap_eq_finiteFieldFrobenius_inv p n hcard f x kbar
  obtain ⟨e,action⟩ := curveLinearCoinvariantsInput B U ℓ k f j kbar p n hcard hℓp x E b _ ct φ hφ
  obtain ⟨u,hu⟩ := (matrixEndomorphismCoinvariants_fixed σ rank (etaleFundamentalGroupMap f x).toMonoidHom.ker φ).exists_hasEigenvector
  obtain ⟨eq,nz⟩ := Module.End.hasEigenvector_iff.mp hu
  have fixed := Module.End.mem_eigenspace_iff.mp eq
  rw [one_smul] at fixed
  apply Module.End.hasEigenvalue_of_hasEigenvector (f:=C.rationalGeometricCompactlySupportedFrobenius f j kbar 2 E p n hcard)
    (μ:=(Fintype.card k:E)) (x:=e.symm u)
  refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
  · apply e.injective
    rw [action,map_smul,e.apply_symm_apply,fixed,hcard]
  · intro zero
    exact nz ((e.apply_symm_apply u).symm.trans ((congrArg e zero).trans (map_zero e)))

include j kbar hcard in
/-- End of the selected part is an actual coefficient system over one finite
extension of the adic field. Its stalk traces in every power, and the
alternating compact traces over every finite extension of the base, are
determined by the weight-filtered roots of the given mixed representation. -/
theorem curveFrobenius_weightEndTraceFormula (hℓp : ℓ ≠ p) (x : GeometricPoint U.obj) {r : ℕ}
    (ρ : Γ x →* GL (Fin r) ℚ_[ℓ]) (hr : Continuous ρ)
    (ι : ℚ_[ℓ] →+* ℂ) (w : ℤ) (mixed : IsPointwiseMixedOfWeightLE f x (p^n) ι w ρ)
    (realizable : IsIotaRealizable f x ι ρ) (i : ℤ) :
    let roots (y : closedPoints U.obj) :=
      ((ρ (Fr x y)).val.charpoly.map ι).roots.filter (fun z ↦ ‖z‖ = radius y i)
    let tr (y : closedPoints U.obj) (m : ℕ) :=
      ((roots y).map (· ^ m)).sum * ((roots y).map (fun z ↦ z⁻¹ ^ m)).sum
    ∃ (E : IntermediateField ℚ_[ℓ] ℂ_[ℓ]) (_finiteE : FiniteDimensional ℚ_[ℓ] E)
      (d : ℕ) (b : Module.Basis (Fin d) ℚ_[ℓ] E) (ι' : E →+* ℂ) (s : ℕ) (σ : Γ x →* GL (Fin s) E),
      let τ := kroneckerRepresentation (contragredient σ) σ
      ∃ ct : Continuous (restrictScalarsRep b τ), (∀ c, ι' (algebraMap ℚ_[ℓ] E c) = ι c) ∧
      (∀ y : closedPoints U.obj, ((σ (Fr x y)).val.charpoly.map ι').roots = roots y) ∧
      (∀ (y : closedPoints U.obj) (m : ℕ), ι' (((τ (Fr x y)).val ^ m).trace) = tr y m) ∧
      ∀ (N : ℕ), 0 < N →
        ∑ᶠ (y : closedPoints U.obj) (_ : residueDegree f y.val ∣ N),
          (residueDegree f y.val : ℂ) * tr y (N / residueDegree f y.val) =
        ι' (∑ a ∈ Finset.range 3, (-1 : E)^a *
          (letI := (restrictScalarsRepCoefficientSheaf B U x b τ ct).rationalCohomologyModule f j kbar (a:ℤ) E
           LinearMap.trace E _ (((restrictScalarsRepCoefficientSheaf B U x b τ ct).rationalGeometricCompactlySupportedFrobenius
             f j kbar (a:ℤ) E p n hcard)^N))) := by
  classical
  intro roots tr
  obtain ⟨E,d,b,ι',s,σ,agree,hσ,hs⟩ := curveFrobenius_weightRepresentation B U ℓ f j kbar p n hcard hℓp x ρ hr ι w mixed realizable i
  let : FiniteDimensional ℚ_[ℓ] E := Module.Finite.of_basis b
  let τ := kroneckerRepresentation (contragredient σ) σ
  have ct := continuous_restrictScalarsRep_kroneckerRepresentation b (continuous_restrictScalarsRep_contragredient b hσ) hσ
  have atPoint (y : closedPoints U.obj) (m : ℕ) : ι' (((τ (Fr x y)).val ^ m).trace) = tr y m := by
    simpa only [tr,hs] using matrixEndomorphism_tracePowers σ ι' (Fr x y) m
  refine ⟨E,inferInstance,d,b,ι',s,σ,ct,agree,hs,atPoint,?_⟩
  intro N hN
  have formula := curveLinearTraceFormulaInput B U ℓ k f j kbar p n hcard hℓp x E b τ ct N hN
  rw [← formula]
  let h := ι'.toAddMonoidHom
  change _ = h _
  rw [h.map_finsum_of_injective ι'.injective]
  apply finsum_congr
  intro y
  rw [h.map_finsum_Prop]
  apply finsum_congr
  intro _
  change _ = ι' (_ * _)
  rw [map_mul,map_natCast,atPoint]

end DimensionGrowth
