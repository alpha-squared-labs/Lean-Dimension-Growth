/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.TraceFormulaDctfFinal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CoefficientTwistedTraceFormula

/-! The finite-coefficient and rational scalar-twisted trace formulae for separated schemes
of finite type, using Stacks 03V3 on the finite coefficient algebra. The comparison of
restriction of scalars and the integral lattice follows StacksFrontier's coefficient-level
trace proof on curves. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.FilteredDerived AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale Stacks.ConstantSheaf Stacks.Frobenius
open Stacks.EtaleCohomology Stacks.InverseSystem
open scoped Matrix
namespace DimensionGrowth
universe u
set_option autoImplicit false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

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

/-- Restricting the 03V3 trace from the finite coefficient algebra to its base ring also computes the trace after multiplication by its scalar. -/
theorem coefficientScalar_levelTrace [Module.Free ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    (hℓp : ℓ ≠ p) [Fintype (rationalPoints f)] (n : ℕ)
    (c : O) :
    ∃ (hP : StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj
        (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar
          (LAdicSheaf.levelComplex B X ℓ (representationLAdicSheaf B X x e₀
            ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) n))))
      (hKs : HasPerfectStalks (coeffLevelRing ℓ O (n + 1)) (coeffLevelComplex b B X x σ hρ n)),
      Stacks.Trace.commutativeAdditiveCommutatorQuotientEval (ZMod (ℓ ^ (n + 1)))
          (perfectDerivedTrace (ZMod (ℓ ^ (n + 1))) ⟨_, hP⟩ (DerivedCategory.Plus.ι.map
            (canonicalCompactSupportFrobenius.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar p q hcard
                (LAdicSheaf.levelComplex B X ℓ (representationLAdicSheaf B X x e₀
                  ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) n) ≫
              (compactSupportFrobeniusFunctor.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar).map
                (LAdicSheaf.levelComplexMap (representationLAdicSheafMap B X x e₀ hρ hρ
                  (coefficientScalarRingHom b m c)
                  (fun g => coefficientScalarRingHom_commute b m c (σ g).val)) n)))) =
        ∑ y : rationalPoints f, Algebra.trace (ZMod (ℓ ^ (n + 1))) (coeffLevelRing ℓ O (n + 1))
          (coeffLevelRing.of ℓ O (n + 1) c *
            Stacks.Trace.commutativeAdditiveCommutatorQuotientEval (coeffLevelRing ℓ O (n + 1))
              (perfectDerivedTrace (coeffLevelRing ℓ O (n + 1))
                ⟨_, hKs (rationalGeometricPoint kbar y.val)⟩
                (DerivedCategory.Q.map (rationalPointStalkFrobenius.{u, 0}
                  (coeffLevelRing ℓ O (n + 1)) kbar p q hcard y.val
                  (coeffLevelComplex b B X x σ hρ n))))) := by
  have : NeZero (ℓ ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hΛ : (Nat.card (coeffLevelRing ℓ O (n + 1)) : k) ≠ 0 := by
    rw [Nat.card_congr (coeffLevelBasis ℓ b (n + 1)).equivFun.toEquiv, Nat.card_fun, Nat.card_zmod,
      Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow]
    refine pow_ne_zero _ (pow_ne_zero _ ?_)
    rw [Ne, CharP.cast_eq_zero_iff k p]
    intro hdvd
    exact hℓp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : ℓ.Prime)).1 hdvd).symm
  obtain ⟨hKs, hperf, htr⟩ := perfectDerivedTrace_canonicalCompactSupportFrobenius_eq_sum_of_isCtf_of_isSeparated
    (kbar:=kbar) (p:=p) (q:=q) (hcard:=hcard) (B:=B) hΛ f J
    (coeffLevelComplex b B X x σ hρ n) X.property (isCtf_coeffLevelComplex b B X x σ hρ n)
  obtain ⟨hres, htw⟩ :=
    perfectDerivedTrace_canonicalCompactSupportFrobenius_comp_restrictScalarsEndo
      (algebraMap (ZMod (ℓ ^ (n + 1))) (coeffLevelRing ℓ O (n + 1)))
      (restrictScalarsSMulNatTrans _ (coeffLevelRing.of ℓ O (n + 1) c)) f J kbar p q hcard
      (preservesFiniteProjective_restrictScalars_algebraMap _ _) _ hperf
  let I := (compactSupportFrobeniusFunctor.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar).mapIso
    (coeffLevelComplexRestrictIso b B X x σ hρ n)
  have hP := StacksDraft.Perfect.isPerfect_of_iso (DerivedCategory.Plus.ι.mapIso I).symm hres
  refine ⟨hP, hKs, ?_⟩
  have hcomm : DerivedCategory.Plus.ι.map
        (canonicalCompactSupportFrobenius.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar p q hcard
            ((etaleModuleRestrictScalars (algebraMap (ZMod (ℓ ^ (n + 1)))
              (coeffLevelRing ℓ O (n + 1))) X.obj).mapCochainComplexPlus.obj
              (coeffLevelComplex b B X x σ hρ n)) ≫
          (compactSupportFrobeniusFunctor.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar).map
            (etaleModuleRestrictScalarsComplexEndo (algebraMap (ZMod (ℓ ^ (n + 1)))
              (coeffLevelRing ℓ O (n + 1)))
              (restrictScalarsSMulNatTrans _ (coeffLevelRing.of ℓ O (n + 1) c))
              (coeffLevelComplex b B X x σ hρ n))) ≫ (DerivedCategory.Plus.ι.mapIso I).hom =
      (DerivedCategory.Plus.ι.mapIso I).hom ≫ DerivedCategory.Plus.ι.map
        (canonicalCompactSupportFrobenius.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar p q hcard
            (LAdicSheaf.levelComplex B X ℓ (representationLAdicSheaf B X x e₀
              ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) n) ≫
          (compactSupportFrobeniusFunctor.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar).map
            (LAdicSheaf.levelComplexMap (representationLAdicSheafMap B X x e₀ hρ hρ
              (coefficientScalarRingHom b m c)
              (fun g => coefficientScalarRingHom_commute b m c (σ g).val)) n)) := by
    have hπ := (canonicalCompactSupportFrobeniusNatTrans.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar p q
      hcard).naturality (coeffLevelComplexRestrictIso b B X x σ hρ n).hom
    have hψ := congrArg (compactSupportFrobeniusFunctor.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar).map
      (coeffLevelComplexRestrictIso_smul b B X x σ hρ n c)
    rw [Functor.map_comp, Functor.map_comp] at hψ
    simp only [Functor.mapIso_hom, ← Functor.map_comp, I]
    congr 1
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hψ).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hπ.symm).trans (Category.assoc _ _ _))))
  refine (congrArg _ (perfectDerivedTrace_congr _ ⟨_, hres⟩ ⟨_, hP⟩
    (DerivedCategory.Plus.ι.mapIso I) _ _ hcomm).symm).trans ?_
  refine (congrArg _ htw).trans ?_
  refine (congrArg (fun z => Stacks.Trace.commutativeAdditiveCommutatorQuotientEval
    (ZMod (ℓ ^ (n + 1))) (functorTraceMap (ModuleCat.restrictScalars.{u + 1}
      (algebraMap (ZMod (ℓ ^ (n + 1))) (coeffLevelRing ℓ O (n + 1))))
      (restrictScalarsSMulNatTrans _ (coeffLevelRing.of ℓ O (n + 1) c))
      (preservesFiniteProjective_restrictScalars_algebraMap _ _) z)) htr).trans ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact eval_functorTraceMap_restrictScalarsSMulNatTrans _ _ _ _

/-- The reduction of the weighted matrix trace agrees with the perfect trace at every finite level. -/
theorem coefficientScalar_levelMatrixTrace [Module.Free ℤ_[ℓ] O]
    [Module.Finite ℤ_[ℓ] O] (hℓp : ℓ ≠ p)
    [Fintype (rationalPoints f)] (n : ℕ) (c : O) :
    ∃ hP : StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj
        (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar
          (LAdicSheaf.levelComplex B X ℓ (representationLAdicSheaf B X x e₀
            ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) n))),
      Stacks.Trace.commutativeAdditiveCommutatorQuotientEval (ZMod (ℓ ^ (n + 1)))
          (perfectDerivedTrace (ZMod (ℓ ^ (n + 1))) ⟨_, hP⟩ (DerivedCategory.Plus.ι.map
            (canonicalCompactSupportFrobenius.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar p q hcard
                (LAdicSheaf.levelComplex B X ℓ (representationLAdicSheaf B X x e₀
                  ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) n) ≫
              (compactSupportFrobeniusFunctor.{u, 0} (ZMod (ℓ ^ (n + 1))) f J kbar).map
                (LAdicSheaf.levelComplexMap (representationLAdicSheafMap B X x e₀ hρ hρ
                  (coefficientScalarRingHom b m c)
                  (fun g => coefficientScalarRingHom_commute b m c (σ g).val)) n)))) =
        ∑ y : rationalPoints f, PadicInt.toZModPow (n + 1) (Algebra.trace ℤ_[ℓ] O
          (c * (σ (geometricFrobeniusFamily f x
            (rationalPointsEquivDegreeOne f y).val)).val.trace)) := by
  obtain ⟨hP, hKs, h⟩ := coefficientScalar_levelTrace b B X x σ hρ f J kbar p q hcard hℓp n c
  refine ⟨hP, h.trans (Finset.sum_congr rfl fun y _ => ?_)⟩
  refine (congrArg (fun t => Algebra.trace (ZMod (ℓ ^ (n + 1))) (coeffLevelRing ℓ O (n + 1))
    (coeffLevelRing.of ℓ O (n + 1) c * t))
    (eval_localTerm_coeffLevelComplex b B X x σ hρ f kbar p q hcard n y
      (hKs (rationalGeometricPoint kbar y.val)))).trans ?_
  rw [← map_mul, algebraTrace_coeffLevelRing_of ℓ b]


variable
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]

/-- Passing through the integral tower yields the rational trace twisted by a coefficient scalar. -/
theorem coefficientScalar_rationalTrace [Module.Free ℤ_[ℓ] O]
    [Module.Finite ℤ_[ℓ] O] (hℓp : ℓ ≠ p)
    [Fintype (rationalPoints f)] (c : O) :
    ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) *
        LinearMap.trace ℚ_[ℓ]
          (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f J kbar
            (representationLAdicSheaf B X x e₀
              ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) i)
          (LinearMap.baseChange ℚ_[ℓ] (limMap
            (LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B X ℓ f J kbar
                (representationLAdicSheaf B X x e₀
                  ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ) i
                (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] f J kbar p q hcard) ≫
              LAdicSheaf.geometricCompactlySupportedCohomologySystemMap f J kbar
                (representationLAdicSheafMap B X x e₀ hρ hρ (coefficientScalarRingHom b m c)
                  (fun g => coefficientScalarRingHom_commute b m c (σ g).val)) i)).hom) =
      ((∑ y : rationalPoints f, Algebra.trace ℤ_[ℓ] O
          (c * (σ (geometricFrobeniusFamily f x
              (rationalPointsEquivDegreeOne f y).val)).val.trace) :
        ℤ_[ℓ]) : ℚ_[ℓ]) := by
  have hF := powExact_etaleLevel_representationLAdicSheaf B X x
    ((Units.map (coefficientMatrixRingHom b m).toMonoidHom).comp σ) hρ
  have hE := fun n => coefficientScalar_levelMatrixTrace b B X x σ hρ f J kbar p q hcard hℓp
    n c
  refine (LAdicSheaf.alternating_trace_comp_of_flat f J kbar p q hcard _ hF (fun n => (hE n).fst)
    _).trans ?_
  refine congrArg _ (eq_of_toZModPow_succ_eq fun n => ?_)
  rw [toZModPow_padicTrace, map_sum]
  exact (hE n).snd

end DimensionGrowth
