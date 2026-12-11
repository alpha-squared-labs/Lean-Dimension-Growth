/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightCoefficientScalarTrace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CoefficientTwistedTraceFormulaPow

/-! Scalar-twisted traces over all finite extensions of a geometrically connected parameter scheme. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.FilteredDerived AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale Stacks.ConstantSheaf Stacks.Frobenius
open Stacks.EtaleCohomology Stacks.InverseSystem
open scoped Matrix
namespace DimensionGrowth
universe u
set_option autoImplicit false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] {d : ℕ}
  (b : Module.Basis (Fin d) ℤ_[ℓ] O) {m : ℕ}
  (B : BigEtaleSite.{u}) (X : B.Scheme) [ConnectedSpace X.obj] (x : GeometricPoint X.obj)
  (σ : EtaleFundamentalGroup X.obj x →* GL (Fin m) O)
  (hρ : Continuous ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ))
  [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [IsNoetherian X.obj]
  {k : Type u} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [QuasiCompact f] [IsSeparated f] (J : CompactificationOf (Over.mk f)) (kbar : Type u)
  [Field kbar] [IsAlgClosed kbar] [Algebra k kbar] [Algebra.IsAlgebraic k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] [CharP kbar p] (hcard : Fintype.card k = p ^ q)

local notation "e₀" => canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x

/-- The degree-one local terms are the rational stalk traces of the same scalar action. -/
theorem coefficientScalar_stalkTrace [Module.Free ℤ_[ℓ] O]
    [Module.Finite ℤ_[ℓ] O] (hℓp : ℓ ≠ p) (c : O) :
    ∑ᶠ (y : closedPoints X.obj) (_ : residueDegree f y.val = 1),
        LinearMap.trace ℚ_[ℓ] _
          (LAdicSheaf.rationalStalkMap (representationLAdicSheafMap B X x e₀ hρ hρ
              (coefficientScalarRingHom b m c)
              (fun g => coefficientScalarRingHom_commute b m c (σ g).val))
              (geometricPointAt X.obj y.val) ∘ₗ
            LAdicSheaf.rationalStalkFrobenius B X ℓ (representationLAdicSheaf B X x e₀
              ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) y.val
              (finite_residueField f y.val y.property) ^ 1) =
      ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) * LinearMap.trace ℚ_[ℓ] _
        (((ModuleCat.extendScalars.{0, 0, u + 1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map
            (LAdicSheaf.geometricCompactlySupportedCohomologyMap f J kbar
              (representationLAdicSheafMap B X x e₀ hρ hρ (coefficientScalarRingHom b m c)
                (fun g => coefficientScalarRingHom_commute b m c (σ g).val)) i)).hom ∘ₗ
          (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f J kbar p q hcard
            (representationLAdicSheaf B X x e₀
              ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) i).hom) := by
  have : Fintype (rationalPoints f) := @Fintype.ofFinite _ (finite_rationalPoints f)
  have h := coefficientScalar_rationalTrace b B X x σ hρ f J kbar p q hcard hℓp c
  refine Eq.trans ?_ ((finsum_congr fun i => congrArg (fun z =>
    (if Even i then (1 : ℚ_[ℓ]) else -1) * LinearMap.trace ℚ_[ℓ] _ z)
    (baseChange_limMap_pullback_comp_systemMap B X ℓ f J kbar p q hcard _ _ i)).symm.trans h).symm
  rw [finsum_residueDegree_eq_one_eq_sum f, PadicInt.coe_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [trace_rationalStalkMap_coefficientScalar_comp_rationalStalkFrobenius_pow B X x b σ hρ f c,
    pow_one, PadicInt.algebraMap_apply]

omit [Fintype k] [CharP k p] in
/-- The scalar-twisted identity after an arbitrary finite extension of the arithmetic field. -/
theorem coefficientScalar_extensionTrace [Module.Free ℤ_[ℓ] O]
    [Module.Finite ℤ_[ℓ] O] (hℓp : ℓ ≠ p)
    (hgc : GeometricallyConnected f) (c : O)
    (k' : Type u) [Field k'] [Fintype k'] [Algebra k k'] [Module.Finite k k']
    [Algebra k' kbar] [IsScalarTower k k' kbar] [CharP k' p]
    [IsNoetherian (fieldExtensionScheme B X f k').obj] (q' : ℕ)
    (hcard' : Fintype.card k' = p ^ q') :
    ∑ᶠ (y : closedPoints (fieldExtensionScheme B X f k').obj)
        (_ : residueDegree (pullback.snd f (specAlgebraMap k k')) y.val = 1),
        LinearMap.trace ℚ_[ℓ] _
          (LAdicSheaf.rationalStalkMap (LAdicSheaf.inverseImageMap (fieldExtensionProj B X f k')
              (representationLAdicSheafMap B X x e₀ hρ hρ (coefficientScalarRingHom b m c)
                (fun g => coefficientScalarRingHom_commute b m c (σ g).val)))
              (geometricPointAt _ y.val) ∘ₗ
            LAdicSheaf.rationalStalkFrobenius B (fieldExtensionScheme B X f k') ℓ
            (LAdicSheaf.inverseImage (fieldExtensionProj B X f k')
              (representationLAdicSheaf B X x e₀
                ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ)) y.val
            (finite_residueField (pullback.snd f (specAlgebraMap k k')) y.val y.property) ^ 1) =
      ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) * LinearMap.trace ℚ_[ℓ] _
        (((ModuleCat.extendScalars.{0, 0, u + 1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map
            (LAdicSheaf.geometricCompactlySupportedCohomologyMap
              (X := fieldExtensionScheme B X f k') (pullback.snd f (specAlgebraMap k k'))
              (compactificationFieldBaseChange f J k') kbar
              (LAdicSheaf.inverseImageMap (fieldExtensionProj B X f k')
                (representationLAdicSheafMap B X x e₀ hρ hρ (coefficientScalarRingHom b m c)
                  (fun g => coefficientScalarRingHom_commute b m c (σ g).val))) i)).hom ∘ₗ
          (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B
            (fieldExtensionScheme B X f k') ℓ (pullback.snd f (specAlgebraMap k k'))
            (compactificationFieldBaseChange f J k') kbar p q' hcard'
            (LAdicSheaf.inverseImage (fieldExtensionProj B X f k')
              (representationLAdicSheaf B X x e₀
                ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ)) i).hom) := by
  have : Algebra.IsAlgebraic k' kbar := Algebra.IsAlgebraic.tower_top (K := k) k'
  let s := specAlgebraMap k k'
  have : ConnectedSpace (fieldExtensionScheme B X f k').obj :=
    hgc.geometrically_connectedSpace s (pullback.fst f s) (pullback.snd f s)
      (IsPullback.of_hasPullback f s)
  obtain ⟨x', rfl⟩ := exists_geometricPoint_map_pullback_fst f k' x
  let g := fieldExtensionProj B X f k'
  let ρ := (Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ
  let φ := (etaleFundamentalGroupMap g.hom x').toMonoidHom
  let σ' := σ.comp φ
  have hρ' : Continuous ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ') :=
    hρ.comp (etaleFundamentalGroupMap g.hom x').continuous
  let β := (nonempty_pullback_inverse_iso B g x').some
  let Φ := asIso (representationLAdicSheafInverseImageHom B g x' β ρ hρ)
  have hΦ := representationLAdicSheafInverseImageHom_naturality B g x' β ρ hρ hρ
    (coefficientScalarRingHom b m c) (fun g => coefficientScalarRingHom_commute b m c (σ g).val)
  have h2 := coefficientScalar_stalkTrace b B
    (fieldExtensionScheme B X f k') x' σ' hρ' (pullback.snd f (specAlgebraMap k k'))
    (compactificationFieldBaseChange f J k') kbar p q' hcard' hℓp c
  refine Eq.trans (finsum_congr fun y => finsum_congr fun _ =>
    LAdicSheaf.trace_rationalStalkMap_comp_rationalStalkFrobenius_of_iso Φ _ _ hΦ y.val _ 1)
    (h2.trans (finsum_congr fun i => congrArg (fun z => (if Even i then (1 : ℚ_[ℓ]) else -1) * z)
      ?_))
  have h3 := LAdicSheaf.trace_rationalMap_comp_rationalFrobenius_pow_of_iso
    (pullback.snd f (specAlgebraMap k k')) (compactificationFieldBaseChange f J k') kbar p q' hcard'
    Φ _ _ hΦ i 1
  rw [pow_one, pow_one] at h3
  exact h3.symm

/-- In every positive power, the sum of weighted local coefficient traces computes the rational alternating trace twisted by that coefficient. -/
theorem coefficientScalar_tracePowers [Module.Free ℤ_[ℓ] O]
    [Module.Finite ℤ_[ℓ] O] (hℓp : ℓ ≠ p)
    (hgc : GeometricallyConnected f) (c : O) (N : ℕ) (hN : N ≠ 0) :
    ∑ᶠ (y : closedPoints X.obj) (_ : residueDegree f y.val ∣ N), (residueDegree f y.val : ℚ_[ℓ]) *
        algebraMap ℤ_[ℓ] ℚ_[ℓ] (Algebra.trace ℤ_[ℓ] O
          (c * ((σ (geometricFrobeniusFamily f x y)).val ^ (N / residueDegree f y.val)).trace)) =
      ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) * LinearMap.trace ℚ_[ℓ] _
        (((ModuleCat.extendScalars.{0, 0, u + 1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map
            (LAdicSheaf.geometricCompactlySupportedCohomologyMap f J kbar
              (representationLAdicSheafMap B X x e₀ hρ hρ (coefficientScalarRingHom b m c)
                (fun g => coefficientScalarRingHom_commute b m c (σ g).val)) i)).hom ∘ₗ
          (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f J kbar p q hcard
            (representationLAdicSheaf B X x e₀
              ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) i).hom ^ N) := by
  refine Eq.trans (finsum_congr fun y => finsum_congr fun _ => congrArg (fun z =>
    (residueDegree f y.val : ℚ_[ℓ]) * z)
    (trace_rationalStalkMap_coefficientScalar_comp_rationalStalkFrobenius_pow B X x b σ hρ f c y
      (N / residueDegree f y.val)).symm) ?_
  exact LAdicSheaf.finsum_trace_comp_pow_eq_of_traceFormula B X ℓ f J kbar p q hcard _ _
    (fun k' _ _ _ _ _ _ _ _ q' hcard' => coefficientScalar_extensionTrace b B X x σ hρ
      f J kbar p hℓp hgc c k' q' hcard') N hN

end DimensionGrowth
