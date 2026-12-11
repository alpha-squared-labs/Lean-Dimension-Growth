/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityBoundaryLift
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ConstantRingedLeftUnit
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSmallLisseLevels

/-! Katz–Laumon 2.4.2: on the nonzero-frequency chart, the cohomology
stalk of the original phase tensor is a retract of the ordinary direct-image
stalk of the pulled-back input at the unique lift on the cover. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable (Λ : Type) [CommRing Λ]
local notation "sh" S:arg => EtaleModules.{0,0} Λ S
local notation "unit₀" S:arg => (sheafCompose (Scheme.smallEtaleTopology S) (ModuleCat.uliftFunctor.{1,0} Λ)).obj
  ((constantSheaf (Scheme.smallEtaleTopology S) (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ))

/-- The small constant rank-one module, lifted to the Fourier coefficient
universe, gives the derived tensor unit. -/
def liftedPhaseUnitTensorIso (S : Scheme.{0}) :
    (etaleDerivedTensor.{0,0} Λ S).obj ((DerivedCategory.singleFunctor (sh S) 0).obj (unit₀ S)) ≅ 𝟭 _ := by
  have := Deligne.smallEtaleModuleLift_preservesSheafification S Λ
  let c := (constantCommuteCompose S.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} Λ)).app (ModuleCat.of Λ Λ)
  exact etaleDerivedTensorLeftUnitIso Λ S ((etaleDerivedEquivalence.{0,0} Λ S).functor.mapIso
    ((DerivedCategory.singleFunctor (sh S) 0).mapIso c) ≪≫ etaleDerivedEquivalenceSingleConstantIso Λ S)

open ArtinSchreierTwist EtaleCompactSections Katz BettiPhaseGraph ArtinSchreierTwist.FiniteCoefficients
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r : A)
    [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] [Finite Λ]
    (ψ : AddChar k Λ) (unit : IsUnit (Fintype.card k : Λ))
    (B : BigEtaleSite.{0}) (hA : schemeSizeBelow B.cutoff (Spec (.of A))) (x : GeometricPoint (Spec (.of A)))
    (o : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover k A r))
variable {R : Type} [CommRing R] [Nontrivial R] (q : ℕ) (hq : 0 < q) (ξ : R) (y : Rˣ)
local notation "C₀" => AdjoinRoot (infinityFinitePolynomial q ξ y)
local notation "V₀" => siteObject k r (finiteEtale_fibre k A r).1
local notation "g₀" => (V₀).hom
local notation "π₀" => Spec.algebraMap R (C₀)
local notation "L₀" => Stacks.ArtinSchreier.artinSchreierLevelSheaf k A r Λ ψ B hA x o
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "pb" f:arg => etaleModuleDerivedInverseImage.{0,0} Λ f
variable (j : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R))
    (i : (siteObject k r (finiteEtale_fibre k A r).1).left ⟶ Spec (.of (AdjoinRoot (infinityFinitePolynomial q ξ y))))
    (w : (siteObject k r (finiteEtale_fibre k A r).1).hom ≫ j = i ≫ Spec.algebraMap R (AdjoinRoot (infinityFinitePolynomial q ξ y)))
    (z : GeometricPoint (Spec (CommRingCat.of R))) (zero : (Spec.preimage z.hom).hom ξ = 0)
local notation "lift₀" => infinityBoundaryLift q hq ξ y z.hom zero
local notation "H" S:arg n:arg => DerivedCategory.homologyFunctor (sh S) n

local notation "upstairs" K₀:arg => ((etaleDerivedTensor.{0,0} Λ (V₀).left).obj
  ((DerivedCategory.singleFunctor (sh (V₀).left) 0).obj (unit₀ (V₀).left))).obj ((pb (g₀)).obj K₀)
local notation "Vst" n₀:arg => (H (Spec (.of (C₀))) n₀) ⋙ (Scheme.pointSmallEtale (lift₀)).sheafFiber (A := ModuleCat.{1} Λ)
local notation "Zst" n₀:arg => (H (Spec (.of R)) n₀) ⋙ (Scheme.pointSmallEtale z.hom).sheafFiber (A := ModuleCat.{1} Λ)

/-- The last two ambient identifications in the boundary splitting: take the
unique component of the finite stalk and remove the upstairs tensor unit. -/
def phaseInfinityBoundaryLiftIso (K : DerivedCategory (sh (Spec (.of A)))) (n : ℤ) :
    (Zst n).obj ((pf (π₀)).obj ((pf i).obj (upstairs K))) ≅
      (Vst n).obj ((pf i).obj ((pb (g₀)).obj K)) := by
  let removeUnit := (liftedPhaseUnitTensorIso Λ (V₀).left).app ((pb (g₀)).obj K)
  let pushed := (pf i).mapIso removeUnit
  let E := ((etaleDerivedTensor.{0,0} Λ (V₀).left).obj
    ((DerivedCategory.singleFunctor (sh (V₀).left) 0).obj (unit₀ (V₀).left))).obj ((pb (g₀)).obj K)
  let comp := infinityFiniteBoundaryStalkIso q hq ξ y Λ z zero ((pf i).obj E) n
  exact comp ≪≫ (Scheme.pointSmallEtale (lift₀)).sheafFiber.mapIso ((H (Spec (.of (C₀))) n).mapIso pushed)

local notation "liftIso" K₀:arg n₀:arg => phaseInfinityBoundaryLiftIso Λ r q hq ξ y i z zero K₀ n₀

/-- The phase after compactification, on every ordinary cohomology stalk
at reciprocal coordinate zero, splits off the original input pulled back
to the Artin–Schreier cover and pushed to its compactification. -/
def phaseInfinityBoundaryStalkRetract (K : DerivedCategory (sh (Spec (.of A)))) (n : ℤ) :
    Retract ((Scheme.pointSmallEtale z.hom).sheafFiber.obj ((H (Spec (.of R)) n).obj
      ((pf j).obj (((etaleDerivedTensor.{0,0} Λ (Spec (.of A))).obj
        ((DerivedCategory.singleFunctor (sh (Spec (.of A))) 0).obj (L₀))).obj K))))
      ((Scheme.pointSmallEtale (lift₀)).sheafFiber.obj
      ((H (Spec (.of (C₀))) n).obj ((pf i).obj ((pb (g₀)).obj K)))) :=
  (phaseCompactStalkRetract Λ r ψ unit B hA x o j i (π₀) w K z n).trans (Retract.ofIso (liftIso K n))

/-- The explicit projector at the unique lift is obtained by transporting the
original normalized interior deck sum through the finite projection formula,
the Leray square, the finite stalk decomposition and removal of the unit. -/
theorem phaseInfinityBoundaryStalkRetract_projector (K : DerivedCategory (sh (Spec (.of A)))) (n : ℤ) :
    let ret := phaseInfinityBoundaryStalkRetract Λ r ψ unit B hA x o q hq ξ y j i w z zero K n
    let E := phaseCompactStalkAmbientIso Λ r j i (π₀) w K z n ≪≫ (liftIso K n)
    let F := sheafCompose (Spec (.of A)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} Λ) ⋙
      (DerivedCategory.singleFunctor (sh (Spec (.of A))) 0 ⋙ (etaleDerivedTensor.{0,0} Λ (Spec (.of A))).flip.obj K) ⋙
      (pf j) ⋙ (Zst n)
    ret.r ≫ ret.i = E.inv ≫ F.map ((↑(unit.unit⁻¹) : Λ) • ∑ a : k, ψ a • phaseInverseDeck r Λ a) ≫ E.hom := by
  let c := phaseCompactStalkRetract Λ r ψ unit B hA x o j i (π₀) w K z n
  let u := liftIso K n
  change (u.inv ≫ c.r) ≫ c.i ≫ u.hom = _
  rw [Category.assoc,← Category.assoc c.r,phaseCompactStalkRetract_projector]
  simp only [Iso.trans_inv,Iso.trans_hom,Category.assoc]
  rfl

end DimensionGrowth.Fourier
