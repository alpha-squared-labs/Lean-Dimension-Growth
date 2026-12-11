/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierDirectImage

/-! The compact direct image for a single equation with an arbitrary
coefficient is supported on its zero locus and concentrated in degree two.
This calculation is over the entire affine parameter scheme. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry Polynomial
open Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules HasDerivedCategory.standard
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] (n : ℕ)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin L)).obj (cover L (Polynomial L) Polynomial.X))
    (j₀ : CompactificationOf (Over.mk (affineLineStructureMap L)))
    {S : Type} [CommRing S] [Algebra L S]
local notation "Rₙ" => characterOrderLevel ι ψ n
local notation "ASₙ" => affineLineArtinSchreierSheaf L (Rₙ) (orderTraceCharacterLevel ι ψ L n) B o
local notation "pr" A:arg => Spec.algebraMap A (Polynomial A)
local notation "base" f:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))
local notation "pb" f:arg => etaleModuleInverseImage.{0,0} (Rₙ) f
local notation "Mod" A:arg => EtaleModules.{0,0} (Rₙ) (Spec (.of A))
variable (j : CompactificationOf (Over.mk (Spec.algebraMap S (Polynomial S)))) (a b : S)
    (G : EtaleModules.{0,0} (characterOrderLevel ι ψ n) (Spec (.of S)))
    (hG : IsLocallyFreeEtaleModule (characterOrderLevel ι ψ n) G)
local notation "D" q:arg => multiplierDirectImage (F := L) (S := S) (Rₙ) a b G (ASₙ) j q
variable (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)

include j₀ hG odd nt in
/-- All degrees of the original direct image vanish after any base change
inverting the equation, in particular on its whole principal open. -/
theorem multiplierDirectImage_offZero {A : Type} [CommRing A] [Algebra L A] (f : S →ₐ[L] A)
    (unit : IsUnit (f a)) (q : ℤ) : IsZero ((pb (base f)).obj (D q)) := by
  let j' := j₀.baseChange (multiplierPhase_cartesian (F := L) (f a) (f b) unit)
  have free := isLocallyFreeEtaleModule_inverseImage (Rₙ) (base f) hG
  have van := multiplierPhase_compact_vanish ι ψ L n odd nt (f a) (f b) unit B o j₀ _
    (finite_globalSections_inverseImage_of_isConstructible (Rₙ)
      (isConstructibleEtaleModule_of_isLocallyFreeEtaleModule (Rₙ) free))
  exact ((DerivedCategory.Plus.homologyFunctor (Mod A) q).map_isZero van).of_iso
    (multiplierDirectImageBaseChange (F := L) (Rₙ) f a b G (ASₙ) j j' q)

include j₀ hG odd in
/-- On an arbitrary scheme-theoretic base change killing the equation,
the cohomology of this same direct image vanishes outside degree two. -/
theorem multiplierDirectImage_onZero {A : Type} [CommRing A] [Algebra L A] (f : S →ₐ[L] A)
    (zero : f a = 0) (q : ℤ) (hq : q ≠ 2) : IsZero ((pb (base f)).obj (D q)) := by
  let j' := j₀.baseChange (TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial L A)
  apply IsZero.of_iso _ (multiplierDirectImageBaseChange (F := L) (Rₙ) f a b G (ASₙ) j j' q)
  rw [zero]
  exact zeroMultiplier_compact_concentrated ι ψ L n B o j₀ odd (f b) _
    (isLocallyFreeEtaleModule_inverseImage (Rₙ) (base f) hG) q hq

include hG in
/-- The top direct image on every base change killing the equation is the
geometric-line top factor tensored with the remaining coefficient. -/
theorem multiplierDirectImage_onZero_two {A : Type} [CommRing A] [Algebra L A] (f : S →ₐ[L] A)
    (zero : f a = 0) : Nonempty ((pb (base f)).obj (D 2) ≅
      (pb (Spec.algebraMap L A)).obj ((DerivedCategory.Plus.homologyFunctor _ 2).obj
        ((derivedLowerShriek.{0,0} (affineLineStructureMap L) j₀ (Rₙ)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj (𝟙_ (Mod (Polynomial L)))))) ⊗
        ((pb (base f)).obj G ⊗ (pb (multiplierConstantMap (F := L) (f b))).obj (ASₙ))) := by
  let j' := j₀.baseChange (TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial L A)
  let e := multiplierDirectImageBaseChange (F := L) (Rₙ) f a b G (ASₙ) j j' 2
  refine ⟨e ≪≫ ?_⟩
  rw [zero]
  exact (zeroMultiplier_compact_two ι ψ L n B o j₀ (f b) _
    (isLocallyFreeEtaleModule_inverseImage (Rₙ) (base f) hG)).some

include j₀ odd nt hG in
/-- On the entire affine base, including nonreduced schemes, one multiplier
contributes compact direct image in degree two only. -/
theorem multiplierDirectImage_concentrated (q : ℤ) (hq : q ≠ 2) : IsZero (D q) := by
  let W := Spec (.of S)
  apply isZero_of_forall_isZero_etaleModuleInverseImage (Rₙ) (fun y : W ↦ (GeometricPoint.ofPoint W y).hom)
    (iUnion_range_geometricPoint_ofPoint W)
  intro y
  let x := GeometricPoint.ofPoint W y
  let Ω := x.residueField
  let g : S →+* Ω := (Spec.preimage x.hom).hom
  let := (g.comp (algebraMap L S)).toAlgebra
  let f : S →ₐ[L] Ω := { g with commutes' := fun _ ↦ rfl }
  change IsZero ((pb x.hom).obj (D q))
  rw [← show base f = x.hom from Spec.map_preimage _]
  by_cases z : f a = 0
  · exact multiplierDirectImage_onZero ι ψ L n B o j₀ j a b G hG odd f z q hq
  · exact multiplierDirectImage_offZero ι ψ L n B o j₀ j a b G hG odd nt f (isUnit_iff_ne_zero.mpr z) q

end DimensionGrowth.BettiPhaseGraph
