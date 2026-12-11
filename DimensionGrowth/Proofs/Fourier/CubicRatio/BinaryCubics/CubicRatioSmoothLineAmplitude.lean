/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSmoothSpatialRows
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioProjectiveCompactification
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSpatialRankTransfer
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.BoundednessTorsion
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierPhasePullback

/-! Compact integration of the smooth ternary family along the original
punctured parameter line. The compactified parameter has dimension one. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.CubicRatio
open DimensionGrowth.Fourier WeilDeformation PhasePair EllipticArtinSchreier BettiPhaseGraph
  EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 4000
attribute [local irreducible] characterOrder characterCoefficientField

private theorem trivialOrderSheaf {X : Scheme.{0}} {R : Type} [CommRing R] [Subsingleton R]
    (V : EtaleModules.{0,0} R X) : IsZero V := by
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (Module.subsingleton R _).elim _ _

variable {k K S : Type} [Field k] [Fintype k] [Field K] [CommRing S] [Algebra K S] [Algebra k S]
  [IsNoetherianRing S]
local notation "A" => Poly S 3
local notation "p" => Spec.algebraMap S (A)
local notation "g" => Spec.algebraMap K S
local notation "h" => Spec.algebraMap K (A)
variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (tame : Nat.Coprime 3 (ringChar k))
  (nt : ψ ≠ 1) (n : ℕ) (B : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj
    (cover k (Polynomial k) Polynomial.X))
local notation "Λ" => characterOrderLevel ι ψ (n+1)
local notation "χ" => originalOrderCharacter ι ψ n

include odd tame nt in
theorem smoothTernary_lineCompactZero (F : Poly S 3) (deg : F.totalDegree ≤ 3)
  (good : Set.range (Spec.map (CommRingCat.ofHom (familyCoefficients k 3 F).toRingHom)).base ⊆ (WeilDeformation.parameterOpen k 2 2).carrier)
    [Algebra.FiniteType K S] (jg : CompactificationOf (Over.mk (g)))
    (dim : topologicalKrullDim jg.space ≤ 1) (J : CompactificationOf (Over.mk (h))) (d : ℕ) (high : 6 ≤ d) :
    IsZero (relativeCompactCohomology (Λ) (h) J (affineFourierPhase k (Λ) (χ) B o F) d) := by
    let R := (Λ)
    let c := (χ)
    let L := affineFourierPhase k R c B o F
    let sg := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} R (Spec (.of (A)))) 0
    have : LocallyOfFiniteType (p) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
    let jp := affineCompactification S 3
    let G := (derivedLowerShriek.{0,0} (p) jp R).obj (sg.obj L)
    have le : G.IsLE 3 := (DerivedCategory.Plus.isLE_iff ..).mpr fun i gt ↦ by
      obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
      exact smoothCubic_affineUpperZero k 2 ι ψ n B o odd tame nt F deg good jp q (by omega)
    have : LocallyOfFiniteType (g) := HasRingHomProperty.Spec_iff.mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
    have fib (y : Spec (.of K)) : topologicalKrullDim (jg.toBase.fiber y) ≤ 1 :=
      (jg.toBase.fiberι y).isEmbedding.isInducing.topologicalKrullDim_le.trans dim
    have cap : ((derivedLowerShriek.{0,0} (g) jg R).obj G).IsLE (3+(2*1:ℕ)) :=
      (DerivedCategory.Plus.isLE_ι_obj_iff ..).mp (isLE_derivedLowerShriek_of_isTorsionPlus R (g) jg 1 fib G
        (isTorsionPlus_of_finite R _ G) 3 le)
    have fac : (h) = (p) ≫ (g) := by
      rw [←Spec.map_comp]
      apply congrArg Spec.map
      exact CommRingCat.hom_ext (RingHom.ext fun x ↦ IsScalarTower.algebraMap_apply K S (A) x)
    have vanish (f : Spec (.of (A)) ⟶ Spec (.of K)) (eq : f = (p) ≫ (g))
        (j : CompactificationOf (Over.mk f)) :
        IsZero (relativeCompactCohomology R f j L d) := by
      subst f
      let cmp := (derivedLowerShriekCompIso R (p) (g) jp jg j).app ⟨sg.obj L,isTorsionPlus_of_finite R _ _⟩
      exact (DerivedCategory.Plus.isZero_homology_of_isLE ((derivedLowerShriek.{0,0} (g) jg R).obj G) (3+(2*1:ℕ)) (d:ℤ) (by omega)).of_iso
        ((DerivedCategory.Plus.homologyFunctor _ (d:ℤ)).mapIso cmp)
    exact vanish (h) fac J

variable {W : Type} [CommRing W] [Nontrivial W] [Algebra k W] [IsAlgClosed K] [Algebra K W]
  (r : W) (C : TauCeti.Compactification (Spec.algebraMap K W)) (et : Algebra.Etale W (KummerSign.Cover (1:W)))

include odd in
/-- For quadratic unit one, vanishing at every positive precision of the
original additive phase kills the public tower rank. -/
theorem compactRank_of_positivePhase (two : IsUnit (2:K)) (d : ℕ) (van : ∀ n, IsZero
    (relativeCompactCohomology (characterOrderLevel ι ψ (n+1)) (Spec.algebraMap K W) (EndpointOrthogonality.stacksCompactification C)
      (affineFourierPhase k _ (originalOrderCharacter ι ψ n) B o r) d)) :
    compactTowerRank C.j (signedTower (k:=k) r 1 et) ι ψ d = 0 := by
  apply spatialRatio_rankZero_of_twice ι ψ r C et two odd d
  intro i
  cases i with
  | zero =>
    let R := characterOrderLevel ι ψ 0
    have : Subsingleton R := Ideal.Quotient.subsingleton_iff.mpr (by simp)
    exact (trivialOrderSheaf (R:=R) _).eq_of_src _ _
  | succ n =>
    rw [orderTrace_originalCharacter ι ψ n]
    obtain ⟨iso⟩ := multiplierPhaseCharacterIso (originalOrderCharacter ι ψ n) B o r (Stacks.ArtinSchreier.etale_ring k r)
    exact ((van n).of_iso ((multiplierCompactDegree _ (Spec.algebraMap K W) (EndpointOrthogonality.stacksCompactification C)
      (d:ℤ)).mapIso iso)).eq_of_src _ _

end DimensionGrowth.CubicRatio
