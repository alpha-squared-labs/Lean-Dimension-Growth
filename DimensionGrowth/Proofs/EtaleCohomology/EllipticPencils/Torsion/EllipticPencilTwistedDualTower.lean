/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilTwistReduction
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTorsionBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSheafBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientSquareMap
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactBaseChange

/-! The coefficient transitions of the twisted torsion dual on the
discriminant open, and their extensions by zero on a compactification.
The source of a functional changes along the elliptic doubling map,
and its value changes along the reduction of the original character. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical TensorProduct
namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections

variable (k : Type) [Field k] [Fintype k] {K : Type} [Field K] [Algebra k K]
  [NeZero (2:K)] [NeZero (3:K)] (m d e : K)
local notation "S" => Spec (CommRingCat.of (FixedSquareEllipticOpen.Ring m d e))
local notation "i" j => algebraMap (ZMod (2^j)) (Level k j)
local notation "r" j => EllipticHalving.levelReduction j
local notation "s" j => reduce k (Nat.le_succ j)
local notation "T" j => torsionModuleSheaf m d e j
local notation "Q" j => levelSheaf (k := k) (parameter m d e) (parameterCover_etale_over k m d e) j
local notation "D" j => torsionTwistedDual m d e j k

variable (n : ℕ)

abbrev pencilExtendedTorsionMap :=
  squareSemilinearMap (r n) (i (n+1)) (i n) (s n) (RingHom.ext_zmod _ _)
    (torsionCoefficientIso m d e n)

/-- A morphism of actual sheaves over the same open, semilinear for
the reduction of the character group ring. -/
def torsionTwistedDualReduction : (D (n+1)) ⟶ (restrictCoeff S (s n)).obj (D n) :=
  changeLinearHomSheaf (s n) (pencilExtendedTorsionMap k m d e n)
    (pencilCharacterReduction (k := k) m d e n)

/-- Extension of scalars along the reduction of the finite group ring
recovers the whole lower twisted dual, on the entire parameter open. -/
instance torsionTwistedDualReduction_isIso :
    IsIso (extendSheafMap (s n) (torsionTwistedDualReduction k m d e n)) := by
  let : IsIso (extendSheafMap (s n) (pencilCharacterReduction (k := k) m d e n)) :=
    characterBaseChange_isIso (s n) (parameter m d e) (parameterCover_etale_over k m d e)
      _ _ (change_universal k _)
  exact changeLinearHomSheaf_baseChange_isIso (s n) (pencilExtendedTorsionMap k m d e n)
    (pencilCharacterReduction (k := k) m d e n)
    (extendScalars_rankTwo (i (n+1)) (T (n+1)) (torsionModuleSheaf_rankTwo m d e (n+1)))
    (extendScalars_rankTwo (i n) (T n) (torsionModuleSheaf_rankTwo m d e n))

/-- The reduction of a functional evaluated at a reduced source vector
is the reduction of its value at the higher precision. -/
theorem twistedDualReduction_tensor (Φ : GrothendieckTopology.Point.{0} (S).smallEtaleTopology)
    (z : EtaleLinearHom.fibre Φ (D (n+1))) (x : EtaleLinearHom.fibre Φ (T (n+1))) :
    fibreHomMap _ (Q n) Φ (semilinearStalkMap (s n) (torsionTwistedDualReduction k m d e n) Φ z)
        ((tensorStalk _ (Level k n) (T n) Φ).symm (1 ⊗ₜ
          (semilinearStalkMap (r n) (torsionModuleReduction m d e n) Φ x :
            EtaleLinearHom.fibre Φ (T n)))) =
      semilinearStalkMap (s n) (pencilCharacterReduction (k := k) m d e n) Φ
        (fibreHomMap _ (Q (n+1)) Φ z ((tensorStalk _ (Level k (n+1)) (T (n+1)) Φ).symm
          (1 ⊗ₜ x))) := by
  let e' := torsionCoefficientIso m d e n
  let sq := RingHom.ext_zmod ((s n).comp (i (n+1))) ((i n).comp (r n))
  let a := pencilExtendedTorsionMap k m d e n
  let b := pencilCharacterReduction (k := k) m d e n
  have adj : (coeffAdj S (r n)).homEquiv _ _ e'.hom = torsionModuleReduction m d e n :=
    coeffAdj_extendSheafMap _ _
  have hi := tensorStalk_unit (F := T (n+1)) (ZMod (2^(n+1))) (Level k (n+1)) Φ x
  have lo := tensorStalk_unit (F := T n) (ZMod (2^n)) (Level k n) Φ
    (semilinearStalkMap (r n) (torsionModuleReduction m d e n) Φ x)
  have w := squareSemilinearMap_stalk_unit (r n) (i (n+1)) (i n) (s n) sq e' Φ x
  rw [adj] at w
  let y := semilinearStalkMap (i (n+1)) ((coeffAdj S (i (n+1))).unit.app (T (n+1))) Φ x
  have lower := (tensorStalk _ (Level k n) (T n) Φ).symm_apply_eq.mpr lo.symm
  have higher := (tensorStalk _ (Level k (n+1)) (T (n+1)) Φ).symm_apply_eq.mpr hi.symm
  rw [higher, lower]
  exact (congrArg (fibreHomMap _ (Q n) Φ
    (semilinearStalkMap (s n) (torsionTwistedDualReduction k m d e n) Φ z)) w.symm).trans
    (changeLinearHomSheaf_stalk_eval Φ (s n) a b z y)

variable (C : TauCeti.Compactification (parameterStructure (fixedSquareDiscriminant m d e)))

/-- The extensions by zero also satisfy coefficient base change at
every adjacent precision on the compactifying curve. -/
theorem compactTwistedDualReduction_isIso :
    IsIso (extendSheafMap (s n) (extendCoefficientMap C.j (s n)
      (torsionTwistedDualReduction k m d e n))) :=
  extendCoefficientMap_baseChange_isIso C.j (s n) (torsionTwistedDualReduction k m d e n)

/-- All the extensions by zero have the coefficient transitions induced
by the twisted dual on the open. -/
def twistedDualCompactSheafTower : ℕᵒᵖ ⥤ Sheaf C.Xbar.smallEtaleTopology AddCommGrpCat.{0} :=
  Functor.ofOpSequence (X := fun j ↦ compactAbelianSheaf C.j (D j))
    fun j ↦ compactAbelianMap C.j (s j) (torsionTwistedDualReduction k m d e j)

abbrev twistedDualCompactTower (degree : ℕ) : ℕᵒᵖ ⥤ AddCommGrpCat.{0} :=
  twistedDualCompactSheafTower k m d e C ⋙ Sheaf.functorH.{0} C.Xbar.smallEtaleTopology degree

/-- Vanishing of the inverse limit of the genuine finite-level compact
degree-zero cohomology groups on the given compactification. -/
theorem twistedDualCompactLimit_degreeZero :
    IsZero (limit (twistedDualCompactTower k m d e C 0)) := by
  apply (limit.isLimit _).isZero_pt
  apply (twistedDualCompactTower k m d e C 0).isZero_iff.mpr
  intro j
  have := compactDegreeZero m d e C (D j.unop) (torsionTwistedDual_rankTwo m d e j.unop k)
  exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (compactCohomology C.j (D j.unop) 0))

/-- Degree zero of the inverse limit of the actual extended sheaves. -/
theorem twistedDualCompactSheafLimit_degreeZero :
    Subsingleton (Sheaf.H.{0} (limit (twistedDualCompactSheafTower k m d e C)) 0) :=
  degreeZero_of_limit _ fun j ↦ compactDegreeZero m d e C (D j.unop)
    (torsionTwistedDual_rankTwo m d e j.unop k)

end DimensionGrowth.FixedSquareEllipticOpen
