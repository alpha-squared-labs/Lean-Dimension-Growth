/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricCurveInputs
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveDegreeOneWeights
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveTraceCoreProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIICurveBoundAffineLineInputs

/-! On a smooth geometrically connected affine curve the lisse monodromy
representation admits a single block decomposition over a finite extension
of the coefficient field. Each block has the same integral weight at all
closed points, before taking compact cohomology. We use the block purity
and curve trace inputs of Weil II 1.5.1 as in Stacks `CurveDegreeOneWeights`. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Matrix Stacks.EtaleCohomology
open Stacks.EtaleCohomology.LAdicSheaf
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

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

include j kbar hcard in
/-- The graded blocks of the actual closed-point representations are pure
on the whole curve. The grading and change of basis are independent of
both the closed point and the extension of the coefficient embedding. -/
theorem curveFrobenius_pureBlocks (hℓp : ℓ ≠ p) (x : GeometricPoint U.obj) {r : ℕ}
    (ρ : EtaleFundamentalGroup U.obj x →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ)
    (ι : ℚ_[ℓ] →+* ℂ) (w : ℤ) (hmix : IsPointwiseMixedOfWeightLE f x (p ^ n) ι w ρ)
    (hreal : IsIotaRealizable f x ι ρ) :
    ∃ (E : IntermediateField ℚ_[ℓ] ℂ_[ℓ]), FiniteDimensional ℚ_[ℓ] E ∧
      ∃ (P : (Matrix (Fin r) (Fin r) E)ˣ) (δ : Fin r → ℤ),
        let Y := fun g ↦ P⁻¹.val * (ρ g).val.map (algebraMap ℚ_[ℓ] E) * P.val
        (∀ g, IsGradedUpper δ (Y g)) ∧ ∀ (t : ℤ) (ι' : E →+* ℂ),
          (∀ c, ι' (algebraMap ℚ_[ℓ] E c) = ι c) → ∃ u : ℤ, u ≤ w ∧
            ∀ (y : closedPoints U.obj) (z : ℂ),
              (((Y (geometricFrobeniusFamily f x y)).toSquareBlock δ t).charpoly.map ι').IsRoot z →
                ‖z‖ = ((p ^ n : ℕ) : ℝ) ^ (((residueDegree f y.val : ℤ) * u : ℝ) / 2) := by
  classical
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  have : CharP kbar p := charP_of_injective_algebraMap (algebraMap k kbar).injective p
  have : Nonempty U.obj := ConnectedSpace.toNonempty
  have hdim : topologicalKrullDim U.obj ≤ 1 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 f).le
  have hFD : ∀ {N : ℕ} (τ : EtaleFundamentalGroup U.obj x →* GL (Fin N) ℚ_[ℓ]) (hτ : Continuous τ)
      (i' : ℤ), FiniteDimensional ℚ_[ℓ]
        (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B U ℓ f j kbar
          (LAdicSheaf.representationSheaf B U x τ hτ) i') :=
    fun τ hτ i' =>
      LAdicSheaf.finite_rationalGeometricCompactlySupportedCohomology_of_topologicalKrullDim_le_one
        B U ℓ f j kbar p n hcard hdim _ i'
  obtain ⟨φ, hφ⟩ := exists_etaleFundamentalGroupMap_eq_finiteFieldFrobenius_inv p n hcard f x kbar
  have htf : ∀ (ι₁ : ℚ_[ℓ] →+* ℂ) (m : ℕ) (τ : EtaleFundamentalGroup U.obj x →* GL (Fin m) ℚ_[ℓ]),
      Continuous τ → SatisfiesFrobeniusTraceFormula ((p ^ n : ℕ) : ℝ) ι₁
        (etaleFundamentalGroupMap f x).toMonoidHom.ker φ
        (fun y : closedPoints U.obj => geometricFrobeniusFamily f x y)
        (fun y => residueDegree f y.val) τ := by
    intro ι₁ m τ hτ
    obtain ⟨e₂, he₂⟩ := Deligne.geometricCurveTopCoinvariants B U ℓ k f j kbar p n hcard hℓp x τ hτ φ hφ
    have : ∀ i' : ℕ, FiniteDimensional ℚ_[ℓ]
        (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B U ℓ f j kbar
          (LAdicSheaf.representationSheaf B U x τ hτ) (i' : ℤ)) :=
      fun i' => hFD τ hτ i'
    exact satisfiesFrobeniusTraceFormula_of_trace_eq (etaleFundamentalGroupMap f x).toMonoidHom.ker
      (p ^ n) (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) ι₁ φ
      (fun y : closedPoints U.obj => geometricFrobeniusFamily f x y)
      (fun y => residueDegree f y.val) τ
      (fun i' : ℕ => ↥(LAdicSheaf.rationalGeometricCompactlySupportedCohomology B U ℓ f j kbar
          (LAdicSheaf.representationSheaf B U x τ hτ) (i' : ℤ)))
      (fun i' => (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B U ℓ f j kbar p n hcard
          (LAdicSheaf.representationSheaf B U x τ hτ) (i' : ℤ)).hom)
      (subsingleton_rationalGeometricCompactlySupportedCohomology_zero_representationSheaf
        B U ℓ f j kbar x τ hτ) e₂ he₂ (fun N hN => curveTraceFormulaInput B U ℓ k f j kbar p n hcard hℓp x τ hτ N hN)
  obtain ⟨r', ρ', hρ', hre⟩ := hreal
  -- the geometric inputs of the purity theorem
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsIntegral U.obj := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth f
  have : IsCurve k f := (isCurve_iff k f).2
    ⟨{ toIsIntegral := ‹_›
       toIsSeparated := inferInstance
       toLocallyOfFiniteType := inferInstance
       toQuasiCompact := inferInstance },
      topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 f⟩
  have hD1 := forall_eq_zero_of_isCurve (K := ℂ_[ℓ]) p n hcard f x ℓ hℓp φ hφ
  have hcomm := commutator_mem_ker_etaleFundamentalGroupMap_of_finite k f x
  have hFr : ∀ y : closedPoints U.obj,
      (φ ^ residueDegree f y.val)⁻¹ * geometricFrobeniusFamily f x y ∈
        (etaleFundamentalGroupMap f x).toMonoidHom.ker := fun y => by
    have := finite_residueField f y.val y.property
    exact inv_pow_mul_geometricFrobeniusFamily_mem_ker p n hcard f x y φ hφ
  have hdeg : ∀ y : closedPoints U.obj, 0 < residueDegree f y.val := fun y =>
    residueDegree_pos f y.val y.property
  have hfinpts : ∀ m : ℕ, 0 < m → {y : closedPoints U.obj | residueDegree f y.val ∣ m}.Finite :=
    fun m hm => (finite_setOf_closedPoints_residueDegree_le f m).subset fun y hy =>
      Nat.le_of_dvd hm hy
  have : Countable (closedPoints U.obj) := by
    have h : (Set.univ : Set (closedPoints U.obj)) =
        ⋃ m : ℕ, {y : closedPoints U.obj | residueDegree f y.val ≤ m} := by
      ext y
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      exact ⟨_, le_rfl⟩
    exact Set.countable_univ_iff.1 (h ▸ Set.countable_iUnion fun m =>
      (finite_setOf_closedPoints_residueDegree_le f m).countable)
  have hqN : 1 < p ^ n := by
    rw [← hcard]
    exact Fintype.one_lt_card
  have hq : (1 : ℝ) < ((p ^ n : ℕ) : ℝ) := by exact_mod_cast hqN
  -- a block form of `ρ ⊗ E`
  obtain ⟨E, hE, P, δ, hup, hirr⟩ := exists_finiteDimensional_isGradedUpper_absolutelyIrreducible
    (k := ℚ_[ℓ]) (K := ℂ_[ℓ]) (fun g : EtaleFundamentalGroup U.obj x => (ρ g).val)
  refine ⟨E,hE,P,δ,hup,?_⟩
  intro t ι' hι'
  obtain ⟨β,hβ,pure⟩ := exists_norm_eq_pow_toSquareBlock_of_isIotaRealizable ι
    (etaleFundamentalGroupMap f x).toMonoidHom.ker φ hcomm hD1
    (fun y : closedPoints U.obj => geometricFrobeniusFamily f x y)
    (fun y => residueDegree f y.val) hFr hdeg hfinpts hq htf ρ hρ ρ' hρ' hre E P δ hup hirr ι' hι' t
  apply exists_int_weight_of_norm_eq_pow ι ι' hι' (fun y : closedPoints U.obj => residueDegree f y.val)
    hdeg hqN _ (fun y => (ρ (geometricFrobeniusFamily f x y)).val.charpoly) _ hmix hβ pure
  intro y
  let M := P⁻¹.val * (ρ (geometricFrobeniusFamily f x y)).val.map (algebraMap ℚ_[ℓ] E) * P.val
  have tri : M.BlockTriangular δ := fun i j h ↦ hup _ i j h
  have eq : M.charpoly = ((ρ (geometricFrobeniusFamily f x y)).val.charpoly).map (algebraMap ℚ_[ℓ] E) := by
    dsimp only [M]
    rw [← Matrix.charpoly_map,Matrix.coe_units_inv]
    exact Matrix.charpoly_units_conj' P _
  rw [← eq,tri.charpoly_eq]
  by_cases ht : t ∈ Finset.univ.image δ
  · exact Finset.dvd_prod_of_mem _ ht
  · have : IsEmpty {i // δ i = t} := ⟨fun ⟨i,hi⟩ ↦ ht (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)⟩
    rw [charpoly_isEmpty]
    exact one_dvd _

end DimensionGrowth
