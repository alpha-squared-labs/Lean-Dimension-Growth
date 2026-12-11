/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierConstantCurve
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveEulerAdditivity
import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientFrobenius
import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactAmplitude

/-! On a punctured projective line the binary length of compact
cohomology is additive through extensions of constant residual sheaves. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.Fourier
open Stacks.EtaleCohomology EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

local notation "Ab" => AddCommGrpCat.{1}
local instance (Y : Scheme.{0}) : HasSheafify Y.smallEtaleTopology Ab :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance (Y : Scheme.{0}) : HasExt.{1} (Sheaf Y.smallEtaleTopology Ab) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} Y.smallEtaleTopology Ab
  have := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} Y.smallEtaleTopology Ab
  exact hasExt_of_enoughInjectives.{1} _

local notation "H" F:arg n:arg => Sheaf.H.{1} F n

section Filtration
open EtaleSiteComparison ParameterProjectiveLine Stacks.Cohomology.CoefficientLift

local instance (Y : Scheme.{0}) : Y.smallEtaleTopology.HasSheafCompose AddCommGrpCat.uliftFunctor.{1,0} where
  isSheaf _ h := Presheaf.isSheaf_comp_of_isSheaf _ _ _ h

local instance (Y : Scheme.{0}) : Y.smallEtaleTopology.PreservesSheafification AddCommGrpCat.uliftFunctor.{1,0} :=
  (smallEtaleCoefficientLiftProperties Y).1

local notation "Λ" => ZMod 2
local notation "line" => AddCommGrpCat.of (ULift.{1} (ZMod 2))

section CompactComparison
variable {U Y : Scheme.{0}} (j : U ⟶ Y) [IsOpenImmersion j]
local notation "J" => Stacks.EtaleCohomology.extensionByZero.{0,0} j

/-- The abelian sheaf of the residual module, in the universe of
the geometric filtration by rank-one binary sheaves. -/
abbrev liftedCurveAbelian {S : Type} [CommRing S] (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S)) :=
  (sheafCompose U.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}).obj (underlyingAbelian F)

private def cohomologyOfLiftIso {Y : Scheme.{0}} (A : Sheaf Y.smallEtaleTopology AddCommGrpCat.{0})
    (B : Sheaf Y.smallEtaleTopology Ab)
    (e : (sheafCompose Y.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}).obj A ≅ B) (n : ℕ) :
    A.H.{0} n ≃ B.H.{1} n :=
  (smallEtaleClassLift A n).toEquiv.trans (sheafHIsoCongr.{1,1} e n).toEquiv

private def liftedCurveCompact {S : Type} [CommRing S] (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (n : ℕ) : compactCohomology j F n ≃ H ((J).obj (liftedCurveAbelian F)) n :=
  cohomologyOfLiftIso (compactAbelianSheaf j F) ((J).obj (liftedCurveAbelian F))
    ((coefficientLiftStacksExtensionByZero j S).app F).symm n

private def liftedBinaryConstant (U : Scheme.{0}) :
    liftedCurveAbelian (constantModTwoModule U) ≅ (constantSheaf U.smallEtaleTopology Ab).obj line := by
  let L := sheafCompose U.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}
  exact L.mapIso (constantUnderlyingAbelian (X := U) (ModuleCat.of Λ Λ)) ≪≫
    (constantCommuteCompose U.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}).app (AddCommGrpCat.of Λ)

end CompactComparison

variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] {U : Scheme.{0}}
    (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j] [IrreducibleSpace U]
    [Finite (punctures K j)]
local notation "J" => Stacks.EtaleCohomology.extensionByZero.{0,0} j
local notation "C" => (constantSheaf U.smallEtaleTopology Ab).obj line

/-- On the given geometric line the binary length of the compact Euler
characteristic is the filtration length times two minus the number of punctures. -/
theorem filteredCurveEuler (n : ℕ) (F : Sheaf U.smallEtaleTopology Ab)
    (filt : HasConstantFiltration line n F) :
    (∀ q ≤ 2, Finite (H ((J).obj F) q)) ∧
      curveBinaryEuler ((J).obj F) = (n : ℤ) * (2 - Nat.card (punctures K j)) := by
  have : Nonempty U := IrreducibleSpace.toNonempty
  let e (d : ℕ) : (binaryCompactGroup K j d) ≃ H ((J).obj C) d :=
    (liftedCurveCompact j (constantModTwoModule U) d).trans
    (sheafHIsoCongr.{1,1} ((J).mapIso (liftedBinaryConstant U)) d).toEquiv
  have finite (d : ℕ) (hd : d ≤ 2) : Finite (H ((J).obj C) d) := by
    let := constantBinaryCurve_finite K j d hd
    exact Finite.of_injective _ (e d).symm.injective
  have : IsProper (lineBase K) := lineProper K
  have bound : topologicalKrullDim U ≤ 1 :=
    j.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans_eq (lineDimension K)
  have : Subsingleton (binaryCompactGroup K j 3) := fourierCompactCohomology_above_dimension j (lineBase K)
    (constantModTwoModule U) (a := 1) (coefficientAnnihilator_of_ring _ (by decide)) bound (by decide)
  obtain ⟨fin, _, eq⟩ := filteredBinaryCompact j n F filt finite (e 3).symm.injective.subsingleton
  have ranks (d : ℕ) (hd : d ≤ 2) : binaryLength (H ((J).obj C) d) = finrank Λ (binaryCompactGroup K j d) := by
    let := constantBinaryCurve_finite K j d hd
    rw [← binaryLength_congr (e d), binaryLength_module Λ (binaryCompactGroup K j d)]
    simp [binaryLength, Nat.prime_two.factorization_self]
  refine ⟨fin, eq.trans (congrArg ((n : ℤ) * ·) ?_)⟩
  unfold curveBinaryEuler
  rw [ranks 0 (by decide), ranks 1 (by decide), ranks 2 (by decide), constantBinaryCurveEuler K j]

/-- For a residual module sheaf with constant binary graded pieces, its
compact Euler characteristic over its own coefficient field is determined
by the rank of its actual stalk at any geometric point. -/
theorem filteredModuleCurveEuler {S : Type} [Field S] [Finite S] [CharP S 2]
    (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S)) (Φ : U.smallEtaleTopology.Point.{0})
    {n : ℕ} (filt : HasConstantFiltration line n (liftedCurveAbelian F)) :
    (finrank S ((fourierCompactModuleFunctor j S 0).obj F) : ℤ) -
      finrank S ((fourierCompactModuleFunctor j S 1).obj F) +
      finrank S ((fourierCompactModuleFunctor j S 2).obj F) =
      (finrank S ((Φ.sheafFiber (A := ModuleCat.{0} S)).obj F) : ℤ) *
        (2 - Nat.card (punctures K j)) := by
  let G := liftedCurveAbelian F
  let M := (Φ.sheafFiber (A := ModuleCat.{0} S)).obj F
  let D := forget₂ (ModuleCat.{0} S) AddCommGrpCat.{0}
  let L := AddCommGrpCat.uliftFunctor.{1,0}
  let st := (Φ.sheafFiberCompIso L).app (underlyingAbelian F) ≪≫ L.mapIso ((Φ.sheafFiberCompIso D).app F)
  let fibre : ((Φ.sheafFiber (A := Ab)).obj G) ≃ M :=
    st.addCommGroupIsoToAddEquiv.toEquiv.trans Equiv.ulift
  obtain ⟨fa, size⟩ := filteredBinaryStalk Φ n G filt
  let : Finite M := Finite.of_equiv _ fibre
  have length : (n : ℤ) = (finrank S M : ℤ) * binaryLength S :=
    size.symm.trans ((binaryLength_congr fibre).trans (binaryLength_module S M))
  obtain ⟨fin, eq⟩ := filteredCurveEuler K j n G filt
  let V (d : ℕ) := (fourierCompactModuleFunctor j S d).obj F
  have ranks (d : ℕ) (hd : d ≤ 2) :
      binaryLength (H ((J).obj G) d) = (finrank S (V d) : ℤ) * binaryLength S := by
    let e : (V d) ≃ H ((J).obj G) d := liftedCurveCompact j F d
    let : Finite (V d) := @Finite.of_injective _ _ (fin d hd) e e.injective
    exact (binaryLength_congr e).symm.trans (binaryLength_module S (V d))
  unfold curveBinaryEuler at eq
  rw [ranks 0 (by decide), ranks 1 (by decide), ranks 2 (by decide), length] at eq
  apply mul_right_cancel₀ (binaryLength_field_pos S).ne'
  change ((finrank S (V 0) : ℤ) - finrank S (V 1) + finrank S (V 2)) * binaryLength S =
    ((finrank S M : ℤ) * (2 - Nat.card (punctures K j))) * binaryLength S
  linear_combination eq

end Filtration

end DimensionGrowth.Fourier
