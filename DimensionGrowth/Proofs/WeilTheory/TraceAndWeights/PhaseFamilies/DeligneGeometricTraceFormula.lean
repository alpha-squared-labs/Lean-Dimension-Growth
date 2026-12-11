/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneLisseGeometricCohomology
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneRepresentationStalkWeights
import Mathlib.LinearAlgebra.Trace

/-! The closed-point trace formula on the original small coefficient tower.
No finite-dimensionality assumption is needed for transport of traces. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Opposite
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open EtaleCompactSections EtaleSiteComparison
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

section Small
variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω] {X : Scheme.{0}}
  (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f)) (ℓ n : ℕ) [Fact ℓ.Prime]
  (S : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ]))
local notation "πk" => fieldBaseChangeProj (Over.mk j.toBase) Ω
local notation "T" => arithmeticPullback (πk) AddCommGrpCat.{0} ⋙
  Sheaf.functorH.{0,0} (fieldBaseChange (Over.mk j.toBase) Ω).smallEtaleTopology n
local notation "E" => extensionByZero j.immersion ℤ_[ℓ]
local notation "L" => ModuleCat.uliftFunctor.{1,0} ℤ_[ℓ]
local notation "Q" => ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])

/-- Rational geometric compact cohomology computed on the small coefficient diagram. -/
abbrev smallGeometricCompactRational : ModuleCat.{1} ℚ_[ℓ] :=
  (Q).obj ((L).obj (limit (S ⋙ (E) ⋙ realizedLinearFunctor ℤ_[ℓ] (T))))

/-- The action on this group induced by the inverse constant-field automorphism. -/
@[expose] def smallGeometricCompactAction (σ : Ω ≃ₐ[k] Ω) :
    Module.End ℚ_[ℓ] (smallGeometricCompactRational Ω f j ℓ n S) :=
  let sk := IsPullback.of_hasPullback j.toBase (specAlgebraMap k Ω)
  let δ := deckCohomology (πk) (baseChangedConstantIso sk σ.symm)
    (baseChangedConstantIso_projection sk σ.symm) n
  ((Q).map ((L).map (lim.map (Functor.whiskerLeft S
    (Functor.whiskerLeft (E) (realizedLinearAction ℤ_[ℓ] (T) δ)))))).hom
end Small

variable (B : BigEtaleSite.{0}) (X : B.Scheme) (ℓ : ℕ)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property)
    (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian X.obj] [Fact ℓ.Prime]

variable {k : Type} [Field k] [Fintype k] (Ω : Type) [Field Ω] [Algebra k Ω]
  (f : X.obj ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))

variable (F : LAdicSheaf B X ℓ) (S : ℕᵒᵖ ⥤ Sheaf X.obj.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ]))
  (e : S ⋙ sheafCompose X.obj.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} ℤ_[ℓ]) ≅ LAdicSheaf.padicTower B X ℓ F)
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

include e in
/-- All powers of geometric Frobenius have equal traces on the two compact cohomology models. -/
theorem smallGeometricCompactAction_trace_pow [CharP Ω p] (σ : Ω ≃ₐ[k] Ω)
    (hσ : ∀ a, σ a = a ^ Fintype.card k) (n N : ℕ) :
    LinearMap.trace ℚ_[ℓ] _ (smallGeometricCompactAction Ω f j ℓ n S σ ^ N) =
    LinearMap.trace ℚ_[ℓ] _ ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
      B X ℓ f j Ω p q hcard F n).hom ^ N) := by
  let u := (lisseGeometricCompactRationalIso B X ℓ Ω f j n F S e).toLinearEquiv
  let a := smallGeometricCompactAction Ω f j ℓ n S σ
  let b := (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j Ω p q hcard F n).hom
  have w := lisseGeometricCompactRationalIso_frobenius B X ℓ Ω f j n F S e p q hcard σ hσ
  have eq : u.conjAlgEquiv ℚ_[ℓ] a = b := by
    ext v
    obtain ⟨x,rfl⟩ := u.surjective v
    exact (congrArg (fun y => u (a y)) (u.symm_apply_apply x)).trans (ConcreteCategory.congr_hom w x)
  change LinearMap.trace _ _ (a ^ N) = LinearMap.trace _ _ (b ^ N)
  rw [← eq, ← map_pow, LinearMap.trace_map]

include e hcard in
/-- Stacks 03V2 on a smooth curve, expressed as the signed traces on the same small
tower in degrees zero, one and two, for every positive finite-field extension degree. -/
theorem smallGeometricCompact_curveTrace_of_lisseCurveTraceFormulaInput
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [IsAlgClosure k Ω] (trace : LisseCurveTraceInput) (hℓ : ℓ ≠ p)
    (lisse : F.IsLisse) (N : ℕ) (pos : 0 < N) :
    ∑ᶠ (v : closedPoints X.obj) (_ : residueDegree f v.val ∣ N), (residueDegree f v.val : ℚ_[ℓ]) *
      lisseClosedPointTracePower B X ℓ f F v (N / residueDegree f v.val) =
    ∑ n ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ n * LinearMap.trace ℚ_[ℓ] _
      (smallGeometricCompactAction Ω f j ℓ n S (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω) ^ N) := by
  have := (Algebra.charP_iff k Ω p).1 inferInstance
  refine (lisseClosedPointTracePower_formula B X ℓ f trace j Ω p q hcard hℓ F lisse N pos).trans (Finset.sum_congr rfl fun n _ => ?_)
  exact congrArg ((-1 : ℚ_[ℓ]) ^ n * ·)
    (smallGeometricCompactAction_trace_pow B X ℓ Ω f j F S e p q hcard _ (fun _ => rfl) n N).symm

end DimensionGrowth.Deligne
