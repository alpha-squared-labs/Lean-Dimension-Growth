/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightSignedGenericOneRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedOrderCells

/-! Compact rows on a decided affine chart of the original constructible
selector, in generic fibre dimension at most one. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Topology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier KummerSign DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
attribute [local irreducible] characterOrder characterCoefficientField

variable {k A R K : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    [CommRing R] [Nontrivial R] [Algebra k R] [IsIntegral (Spec (.of R))] [IsNormal (Spec (.of R))] [IsNoetherianRing R]
    [Field K] [Fintype K] (φ : A →ₐ[k] R) (r u : A) (unit : IsUnit u) (two : IsUnit (2:R))
    (et : Algebra.Etale A (Cover u)) (et' : Algebra.Etale R (Cover (φ u))) (T : OpenClosedCut (Spec (.of A)))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (x : GeometricPoint (Spec (.of R)))
    (B : BigEtaleSite.{0}) (hR : B.Contains (Spec (.of R))) {S : B.Scheme} [IsIntegral S.obj] [IsNormal S.obj] [IsAffine S.obj]
    (g : B.obj (Spec (.of R)) hR ⟶ S) [LocallyOfFiniteType (B.inclusion.map g)] [IsSeparated (B.inclusion.map g)]
    (J : CompactificationOf (Over.mk (B.inclusion.map g))) (f : S.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f]
local notation "O" => ↥(characterOrder ι ψ)
local notation "v" => Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "pb" j:arg => etaleModuleInverseImage.{0,0} (O) (j)
local notation "D" => selectedOrderDiagram r u T ι ψ et ⋙ pb (v)
local notation "row" i:arg => lowerShriekHomology (O) (B.inclusion.map g) J (i)

include odd unit two x et' in
/-- On a chart deciding the prescribed cuts, the original pulled-back
diagram has finite lisse compact rows with real companions at all marks,
in every degree, on one nonempty affine parameter open. -/
theorem selectedCell_genericOneOrderRows
    (tests : ∀ U ∈ T.opens, (∀ y, (v) y ∈ U) ∨ (∀ y, (v) y ∉ U))
    (bound : topologicalKrullDim ((B.inclusion.map g).fiber (genericPoint S.obj)) ≤ 1) :
    ∃ W : S.obj.Opens, IsAffineOpen W ∧ (W : Set S.obj).Nonempty ∧ ∀ [IrreducibleSpace W.toScheme] (y : GeometricPoint W.toScheme) (i : ℤ),
      finiteRealizableOnOpen ι ψ f ((D) ⋙ row i) W y := by
  rcases selectedOrderDiagram_decidedTower φ.toRingHom φ.commutes r u (φ r) (φ u) rfl rfl et et' T ι ψ odd tests with h | h
  · obtain ⟨_,⟨e⟩⟩ := h
    obtain ⟨W,aff,live,rows⟩ := signedGenericOneOrderRows ι ψ (φ r) (φ u) (unit.map φ) two et' x B hR g J f odd bound
    refine ⟨W,aff,live,?_⟩
    intro ir y i
    let a := Functor.isoWhiskerRight (Functor.isoWhiskerRight e.symm (row i)) (pb W.ι)
    exact finiteRealizable_of_iso ι ψ isGeometricallyUnibranch_of_isNormal y (W.ι ≫ f) a (rows y i).1 (rows y i).2
  · refine ⟨⊤,isAffineOpen_top S.obj,Set.univ_nonempty,?_⟩
    intro ir y i
    apply zeroCharacterTower_realizable ι ψ isGeometricallyUnibranch_of_isNormal y ((⊤ : S.obj.Opens).ι ≫ f)
    intro t
    exact (pb (⊤ : S.obj.Opens).ι).map_isZero ((row i).map_isZero (((evaluation _ _).obj t).map_isZero h.2))

end DimensionGrowth.Deligne
