/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularLevelDimension
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiProjectMultiplierCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierOrderRanks
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactModuleDiagram
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionTowerLevels

/-! Free-coordinate integration on the ratio-conic cover of the
geometrically singular ternary cubic, with the fixed quadratic level. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.CubicRatio
open RatioChart BettiPhaseGraph EllipticArtinSchreier EtaleCompactSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 3000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
private theorem compactComparison_unitRows {k Λ A T Z : Type} [Field k] [Fintype k]
    [CommRing Λ] [CommRing A] [CommRing T] [CommRing Z] [Algebra k A] [Algebra k Z]
    {Y : Scheme.{0}} (χ : AddChar k Λ) (p : Spec (.of A) ⟶ Spec (.of T))
    (i : Spec (.of Z) ⟶ Spec (.of T)) (g : Spec (.of T) ⟶ Y)
    (X : CompactificationOf (Over.mk (p ≫ g))) (D : CompactificationOf (Over.mk (i ≫ g)))
    (x : A) (z : Z) (qx qz : ℤ)
    (h : ProjectPhaseComparison χ p i g X D x z qx qz (𝟙_ (EtaleModules.{0,0} Λ (Spec (.of T))))) :
    Nonempty ((multiplierCompactDegree Λ (p ≫ g) X qx).obj (projectMultiplierPhase χ x) ≅
      (multiplierCompactDegree Λ (i ≫ g) D qz).obj (projectMultiplierPhase χ z)) := by
  let unit {W : Scheme.{0}} (f : W ⟶ Spec (.of T)) (N : EtaleModules.{0,0} Λ W) :=
    ((Functor.Monoidal.εIso (etaleModuleInverseImage.{0,0} Λ f)).symm ⊗ᵢ Iso.refl N) ≪≫ λ_ N
  obtain ⟨shift⟩ := h
  exact ⟨(multiplierCompactDegree Λ (p ≫ g) X qx).mapIso (unit p _).symm ≪≫
    shift ≪≫ (multiplierCompactDegree Λ (i ≫ g) D qz).mapIso (unit i _)⟩

variable {k K : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K] [Algebra k K]
    (U : K) (u : U ≠ 0) (Q H : Poly K 2) (s κ : K)
    [Algebra k (Poly (ratioTorusSource U true) 2)] [IsScalarTower k K (Poly (ratioTorusSource U true) 2)]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "S" => ratioTorusSource U true
local notation "R" => Poly (S) 2
local notation "A" => CommAlgCat.of k (R)
local notation "v" => (lambda U true : S)
local notation "c" => algebraMap K (S)
local notation "lift" P:arg => MvPolynomial.map (c) P
local notation "a" => (fun _ : Fin 1 ↦ C (v) * lift (Q+C s) : Fin 1 → (R))
local notation "b" => C (v) * lift H - C ((c) κ * rho U true)
local notation "p" => multiplierSpec (multiplierGround (A) 1)
local notation "i" => multiplierSpec (multiplierZeroMap 1 (A) (a))
local notation "ground" => IsScalarTower.toAlgHom k K (R)
local notation "g" => multiplierSpec (V:=CommAlgCat.of k K) (W:=(A)) (ground)
local notation "Z" => ↥(multiplierZeroRing 1 (A) (a))
local notation "x" => multiplierLinearPhase («S»:=(A)) 1 (a) (b)
local notation "z" => DFunLike.coe (multiplierZeroMap 1 (A) (a)) (b)
variable (n : ℕ)
local notation "Λ" => characterOrderLevel ι ψ n
local notation "χ" => orderTraceCharacterLevel ι ψ k n
local notation "F" r:arg => projectMultiplierPhase (χ) (r)
local notation "row" m:arg J:arg q:arg r:arg => (multiplierCompactDegree (Λ) (m) (J) (q)).obj (F r)
variable (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (L : CompactificationOf (Over.mk (affineLineStructureMap k)))

include u odd nt B o L in
/-- At each original finite precision, the compact row of the
four-variable phase on the conic cover equals the row two degrees lower
on the product with the fixed quadratic level. -/
theorem singularConic_multiplierShift (q : ℤ)
    (X : CompactificationOf (Over.mk ((p) ≫ (g)))) (D : CompactificationOf (Over.mk ((i) ≫ (g)))) :
    Nonempty (row ((p) ≫ (g)) X (q+2) (x) ≅ row ((i) ≫ (g)) D q (z)) := by
  let e := conicEquiv U u
  have : Algebra.FiniteType K (RatioChart.Chart (denom U true)) :=
    Algebra.FiniteType.trans («S»:=Polynomial K) inferInstance inferInstance
  have : Algebra.FiniteType K (S) := Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  have : Algebra.FiniteType K (R) := Algebra.FiniteType.trans («S»:=(S)) inferInstance inferInstance
  have : LocallyOfFiniteType (g) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr ‹Algebra.FiniteType K (R)›)
  apply compactComparison_unitRows
  have comparison := projectMultiplierComparison_of_locallyFree ι ψ k n B o L odd nt K (A) (ground) 1 (a) (b) q X D
    _ (isLocallyFreeEtaleModule_tensorUnit (Λ) _)
  simpa only [Nat.cast_one,mul_one] using comparison

end DimensionGrowth.CubicRatio
