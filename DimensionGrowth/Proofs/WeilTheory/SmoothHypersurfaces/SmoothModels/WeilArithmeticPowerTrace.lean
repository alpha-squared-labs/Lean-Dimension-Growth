/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonArithmeticSchemeTrace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTraceFormulaPow
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal

/-! Compact trace of every positive power, in all dimensions. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth
universe u
variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime]
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  {k : Type u} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [IsSeparated f] [QuasiCompact f] (j : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
  [IsNoetherian X.obj]

/-- On every separated scheme of finite type over the finite field, the
power trace formula applies over the original compactification. -/
theorem arithmeticSchemeExtensionTrace (F : LAdicSheaf.{u, u + 1} B X ℓ) (aux : ℓ ≠ p)
    (N : ℕ) (hN : 0 < N) :
    ∑ᶠ (x : closedPoints X.obj) (_ : residueDegree f x.val ∣ N),
        (residueDegree f x.val : ℚ_[ℓ]) * LinearMap.trace ℚ_[ℓ] _
          (LAdicSheaf.rationalStalkFrobenius B X ℓ F x.val
              (finite_residueField f x.val x.property) ^
            (N / residueDegree f x.val)) =
      ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) * LinearMap.trace ℚ_[ℓ] _
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard F
          i).hom ^ N) := by
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  apply LAdicSheaf.finsum_trace_pow_eq_of_traceFormula B X ℓ f j kbar p q hcard F _ N hN.ne'
  intro k' _ _ _ _ _ _ _ _ q' card'
  have : Algebra.IsAlgebraic k' kbar := Algebra.IsAlgebraic.tower_top (K := k) k'
  have : IsAlgClosure k' kbar := ⟨inferInstance, inferInstance⟩
  exact Marmon.arithmeticSchemeTrace B (fieldExtensionScheme B X f k') ℓ
    (pullback.snd f (specAlgebraMap k k')) (compactificationFieldBaseChange f j k') kbar p q' card' aux
    (LAdicSheaf.inverseImage (fieldExtensionProj B X f k') F)

end DimensionGrowth
