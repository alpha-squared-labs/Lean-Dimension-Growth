/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightSignedTwoCurveComposite
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedOrderCells

/-! Transport the smooth two-curve calculation to the actual selected
tower on a decided affine source; both possible selector outcomes are
handled before the restriction to the intermediate parameter open. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Topology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier KummerSign DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
attribute [local irreducible] characterOrder characterCoefficientField
variable {k K A : Type} [Field k] [Fintype k] [Field K] [Fintype K] [CommRing A] [Algebra k A]
    [Nontrivial A] [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] [IsNoetherianRing A]
    {R : Type} [CommRing R] [Nontrivial R] [Algebra k R] (φ : R →ₐ[k] A)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : R) (unit : IsUnit u) (two : IsUnit (2:A))
    (et : Algebra.Etale R (Cover u)) (et' : Algebra.Etale A (Cover (φ u))) (C : OpenClosedCut (Spec (.of R))) (x : GeometricPoint (Spec (.of A))) (B : BigEtaleSite.{0})
    (hA : B.Contains (Spec (.of A))) (W : B.Scheme) [IsNoetherian W.obj] [IsReduced W.obj] [IrreducibleSpace W.obj]
    (g : B.obj (Spec (.of A)) hA ⟶ W) [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
    [IsSeparated (B.inclusion.map g)]
    (J : CompactificationOf (Over.mk (B.inclusion.map g))) (f : W.obj ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
local notation "X₀" => B.obj (Spec (.of A)) hA
local notation "O" => ↥(characterOrder ι ψ)
local notation "v" => Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "P" => selectedOrderDiagram r u C ι ψ et ⋙ etaleModuleInverseImage.{0,0} (O) (v)
local notation "gm" g:arg => B.inclusion.map (g)
local notation "pull" j:arg => etaleModuleInverseImage.{0,0} (O) (gm j)
local notation "raw" q:arg a:arg h:arg N:arg U:arg i:arg =>
  (((P) ⋙ pull a) ⋙ lowerShriekHomology (O) (gm q ≫ gm h) (N) (i)) ⋙ etaleModuleInverseImage (O) (U).ι

local notation "signedRaw" q:arg a:arg h:arg N:arg U:arg i:arg =>
  (((positivePrecision ⋙ signedPrecisionDiagram ι ψ (φ u) et' (φ r)) ⋙ pull a) ⋙
    lowerShriekHomology (O) (gm q ≫ gm h) (N) (i)) ⋙ etaleModuleInverseImage (O) (U).ι


/-- The same decided affine source and both actual compactifications
determine the compact rows of the original selected diagram after the
intermediate affine-line chart has been restricted. -/
theorem selectedOuterCurveComposite_of_signed (odd : ringChar k ≠ 2)
    (tests : ∀ U ∈ C.opens, (∀ z, (v) z ∈ U) ∨ (∀ z, (v) z ∉ U))
    (S : B.Scheme) [IsNoetherian S.obj] [IsReduced S.obj] [IrreducibleSpace S.obj]
    (s : S.obj ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (signed :
    ∃ V₀ : W.obj.Opens, (V₀ : Set W.obj).Nonempty ∧
      ∀ (V Y : B.Scheme) [IsNoetherian V.obj] [IsNoetherian Y.obj]
      (j : V ⟶ W) [IsOpenImmersion (gm j)], Set.range (gm j).base ⊆ (V₀ : Set W.obj) →
      ∀ (a : Y ⟶ (X₀)) (q : Y ⟶ V) [LocallyOfFiniteType (gm q)] [QuasiCompact (gm q)] [IsSeparated (gm q)], IsPullback (gm a) (gm q) (gm g) (gm j) →
        ∀ [IrreducibleSpace V.obj], IsGeometricallyUnibranch V.obj → ∀ (h : V ⟶ S) [LocallyOfFiniteType (gm h)] [QuasiCompact (gm h)] [IsSeparated (gm h)]
        [SmoothOfRelativeDimension 1 (gm h)] [IsAffineHom (gm h)],
        gm j ≫ f = gm h ≫ s → ∀ (N : CompactificationOf (Over.mk (gm q ≫ gm h))),
        ∃ O₀ : S.obj.Opens, (O₀ : Set S.obj).Nonempty ∧ ∀ U : S.obj.Opens, U ≤ O₀ →
          ∀ [IrreducibleSpace U.toScheme], IsGeometricallyUnibranch U.toScheme → ∀ (z : GeometricPoint U.toScheme) (i : ℤ),
            FiniteLissePrecisionAt ι ψ z (signedRaw q a h N U i) ∧ isRealizableCharacterTower ι ψ z (U.ι ≫ s) (signedRaw q a h N U i)) :
    ∃ V₀ : W.obj.Opens, (V₀ : Set W.obj).Nonempty ∧
      ∀ (V Y : B.Scheme) [IsNoetherian V.obj] [IsNoetherian Y.obj]
      (j : V ⟶ W) [IsOpenImmersion (gm j)], Set.range (gm j).base ⊆ (V₀ : Set W.obj) →
      ∀ (a : Y ⟶ (X₀)) (q : Y ⟶ V) [LocallyOfFiniteType (gm q)] [QuasiCompact (gm q)] [IsSeparated (gm q)], IsPullback (gm a) (gm q) (gm g) (gm j) →
        ∀ [IrreducibleSpace V.obj], IsGeometricallyUnibranch V.obj → ∀ (h : V ⟶ S) [LocallyOfFiniteType (gm h)] [QuasiCompact (gm h)] [IsSeparated (gm h)]
        [SmoothOfRelativeDimension 1 (gm h)] [IsAffineHom (gm h)],
        gm j ≫ f = gm h ≫ s → ∀ (N : CompactificationOf (Over.mk (gm q ≫ gm h))),
        ∃ O₀ : S.obj.Opens, (O₀ : Set S.obj).Nonempty ∧ ∀ U : S.obj.Opens, U ≤ O₀ →
          ∀ [IrreducibleSpace U.toScheme], IsGeometricallyUnibranch U.toScheme → ∀ (z : GeometricPoint U.toScheme) (i : ℤ),
            FiniteLissePrecisionAt ι ψ z (raw q a h N U i) ∧ isRealizableCharacterTower ι ψ z (U.ι ≫ s) (raw q a h N U i) := by
  obtain ⟨V₀,ne,good⟩ := signed
  refine ⟨V₀,ne,?_⟩
  intro V Y _ _ j _ sub a q _ _ _ sq ir uni h _ _ _ _ _ eq N
  obtain ⟨O₀,mem,rows⟩ := good V Y j sub a q sq uni h eq N
  refine ⟨O₀,mem,?_⟩
  intro U subU _ ub y i
  rcases selectedOrderDiagram_decidedTower φ.toRingHom φ.commutes r u (φ r) (φ u) rfl rfl et et' C ι ψ odd tests with yes | no
  · obtain ⟨_,⟨e⟩⟩ := yes
    have h' := rows U subU ub y i
    let iso := Functor.isoWhiskerRight (Functor.isoWhiskerRight (Functor.isoWhiskerRight e.symm (pull a))
      (lowerShriekHomology (O) (gm q ≫ gm h) N i)) (etaleModuleInverseImage.{0,0} (O) U.ι)
    exact finiteRealizable_of_iso ι ψ ub y (U.ι ≫ s) iso h'.1 h'.2
  · apply zeroCharacterTower_realizable ι ψ ub y (U.ι ≫ s)
    intro t
    exact (etaleModuleInverseImage.{0,0} (O) U.ι).map_isZero ((lowerShriekHomology (O) (gm q ≫ gm h) N i).map_isZero
      ((pull a).map_isZero (((evaluation _ _).obj t).map_isZero no.2)))

include unit two et' x J in
/-- The same decided affine source and both actual compactifications
determine the compact rows of the original selected diagram after the
intermediate affine-line chart has been restricted. -/
theorem selectedTwoCurveComposite_realizable [IsAffineHom (gm g)] [SmoothOfRelativeDimension 1 (gm g)] (odd : ringChar k ≠ 2)
    (tests : ∀ U ∈ C.opens, (∀ z, (v) z ∈ U) ∨ (∀ z, (v) z ∉ U))
    (p n : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card K = p^n) (hp : 2 ≠ p)
    (S : B.Scheme) [IsNoetherian S.obj] [IsReduced S.obj] [IrreducibleSpace S.obj]
    (s : S.obj ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] :
    ∃ V₀ : W.obj.Opens, (V₀ : Set W.obj).Nonempty ∧
      ∀ (V Y : B.Scheme) [IsNoetherian V.obj] [IsNoetherian Y.obj]
      (j : V ⟶ W) [IsOpenImmersion (gm j)], Set.range (gm j).base ⊆ (V₀ : Set W.obj) →
      ∀ (a : Y ⟶ (X₀)) (q : Y ⟶ V) [LocallyOfFiniteType (gm q)] [QuasiCompact (gm q)] [IsSeparated (gm q)], IsPullback (gm a) (gm q) (gm g) (gm j) →
        ∀ [IrreducibleSpace V.obj], IsGeometricallyUnibranch V.obj → ∀ (h : V ⟶ S) [LocallyOfFiniteType (gm h)] [QuasiCompact (gm h)] [IsSeparated (gm h)]
        [SmoothOfRelativeDimension 1 (gm h)] [IsAffineHom (gm h)],
        gm j ≫ f = gm h ≫ s → ∀ (N : CompactificationOf (Over.mk (gm q ≫ gm h))),
        ∃ O₀ : S.obj.Opens, (O₀ : Set S.obj).Nonempty ∧ ∀ U : S.obj.Opens, U ≤ O₀ →
          ∀ [IrreducibleSpace U.toScheme], IsGeometricallyUnibranch U.toScheme → ∀ (z : GeometricPoint U.toScheme) (i : ℤ),
            FiniteLissePrecisionAt ι ψ z (raw q a h N U i) ∧ isRealizableCharacterTower ι ψ z (U.ι ≫ s) (raw q a h N U i) := by
  apply selectedOuterCurveComposite_of_signed φ ι ψ r u et et' C B hA W g f odd tests S s
  exact signedTwoCurveComposite_realizable ι ψ (φ r) (φ u) (unit.map φ) two et' x B hA W g J f odd p n card hp S s

end DimensionGrowth.Deligne
