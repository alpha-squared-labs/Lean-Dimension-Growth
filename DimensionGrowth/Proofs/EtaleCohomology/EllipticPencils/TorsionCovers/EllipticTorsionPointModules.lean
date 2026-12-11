/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionCoadditionFibres
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePointsResidueDetection

/-! The finite torsion algebra represents a functor of modules, including
on nonreduced test rings. The counit selects the identity component.
All group laws can be checked in the elliptic groups over the residue
fields of the test ring by formal unramifiedness. -/

@[expose] public noncomputable section
open WeierstrassCurve
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open DimensionGrowth.EllipticArtinSchreier (TwoLevel)
open scoped Classical TensorProduct WeierstrassCurve DimensionGrowth.EllipticArtinSchreier
namespace DimensionGrowth.EllipticHalving

variable {R : Type} [CommRing R] [IsDomain R]
  (a b c i : R) (half : 2*i=1) (smooth : (curve a b c).IsElliptic)
local notation "B" => fullAlgebra a b c i half smooth
local notation "T" => tower a b c i half smooth
local notation "E" => fieldLayer a b c i half smooth
local notation "W" => curve a b c

/-- The identity section stays in the lower summand at each level. -/
def counit : (n : ℕ) → B n →ₐ[R] R
  | 0 => AlgHom.id R R
  | n+1 => (counit n).comp (AlgHom.fst R (B n) (T n).Carrier)

variable (n : ℕ) (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosedIn R K]
  {C D : Type} [CommRing C] [CommRing D] [Algebra R C] [Algebra R D]

def chartZero (C : Type) [CommRing C] [Algebra R C] : B n →ₐ[R] C :=
  (Algebra.ofId R C).comp (counit a b c i half smooth n)

def chartAdd (x y : B n →ₐ[R] C) : B n →ₐ[R] C :=
  (Algebra.TensorProduct.productMap x y).comp (coaddition a b c i half smooth n K)

local notation "O" => chartZero a b c i half smooth n
local notation "A" => chartAdd a b c i half smooth n K

theorem post_chartZero (g : C →ₐ[R] D) : g.comp (O C) = O D := by
  unfold chartZero
  rw [← AlgHom.comp_assoc,Algebra.comp_ofId]

omit [IsFractionRing R K] in
theorem post_chartAdd (g : C →ₐ[R] D) (x y : B n →ₐ[R] C) :
    g.comp (A x y) = A (g.comp x) (g.comp y) := by
  unfold chartAdd
  rw [← AlgHom.comp_assoc,Algebra.TensorProduct.comp_productMap]

variable (L : Type) [Field L] [Algebra R L]

/-- Evaluation in the actual elliptic group of a field point of the test ring. -/
def chartEval (g : C →ₐ[R] L) (x : B n →ₐ[R] C) : TwoLevel (W⁄L).toAffine.Point n :=
  letI := twoNeZeroAbove i half L
  E L n (g.comp x)

local notation "ev" => chartEval a b c i half smooth n

theorem chartEval_zero (g : C →ₐ[R] L) : ev L g (O C) = 0 := by
  let := twoNeZeroAbove i half L
  unfold chartEval
  rw [post_chartZero]
  apply Subtype.ext
  induction n with
  | zero =>
    change pointCongr (fieldModel a b c L) 0 = 0
    exact map_zero _
  | succ n ih => exact (fieldLayer_lower a b c i half smooth L n
      (chartZero a b c i half smooth n L)).trans ih

theorem chartEval_add (g : C →ₐ[R] L) (x y : B n →ₐ[R] C) :
    ev L g (A x y) = ev L g x + ev L g y := by
  unfold chartEval
  rw [post_chartAdd]
  exact coaddition_field a b c i half smooth n K L (g.comp x) (g.comp y)

theorem chartEval_ext {x y : B n →ₐ[R] C} (agree : ∀ (L : Type) [Field L] [Algebra R L]
    (g : C →ₐ[R] L), ev L g x = ev L g y) : x = y := by
  apply unramifiedPoints_ext
  intro p
  let L := p.asIdeal.ResidueField
  let : DecidableEq L := Classical.decEq L
  let := twoNeZeroAbove i half L
  exact (E L n).injective (agree L (IsScalarTower.toAlgHom R C L))

variable (C)

/-- The group object laws on sections hold on every test ring. -/
@[instance_reducible] def chartMonoid : AddCommMonoid (B n →ₐ[R] C) := by
  let : Zero (B n →ₐ[R] C) := ⟨O C⟩
  let : Add (B n →ₐ[R] C) := ⟨A⟩
  exact {
    nsmul := nsmulRec
    zero_add x := chartEval_ext a b c i half smooth n fun L _ _ g ↦ by
      change ev L g (A (O C) x) = _
      rw [chartEval_add,chartEval_zero,zero_add]
    add_zero x := chartEval_ext a b c i half smooth n fun L _ _ g ↦ by
      change ev L g (A x (O C)) = _
      rw [chartEval_add,chartEval_zero,add_zero]
    add_assoc x y z := chartEval_ext a b c i half smooth n fun L _ _ g ↦ by
      change ev L g (A (A x y) z) = ev L g (A x (A y z))
      simp only [chartEval_add,add_assoc]
    add_comm x y := chartEval_ext a b c i half smooth n fun L _ _ g ↦ by
      change ev L g (A x y) = ev L g (A y x)
      rw [chartEval_add,chartEval_add,add_comm] }

local notation "M" => chartMonoid a b c i half smooth n K

def chartEvalHom (g : C →ₐ[R] L) :
    letI := M C
    (B n →ₐ[R] C) →+ TwoLevel (W⁄L).toAffine.Point n :=
  letI := M C
  { toFun := ev L g
    map_zero' := chartEval_zero a b c i half smooth n L g
    map_add' := chartEval_add a b c i half smooth n K L g }

theorem chart_exponent (x : B n →ₐ[R] C) :
    letI := M C
    (2^n : ℕ) • x = 0 := by
  let := M C
  apply chartEval_ext a b c i half smooth n
  intro L _ _ g
  let f := chartEvalHom a b c i half smooth n K C L g
  change f ((2^n : ℕ) • x) = f 0
  rw [map_nsmul,map_zero]
  exact AddSubgroup.torsionBy.nsmul (f x)

@[instance_reducible] def chartModule :
    letI := M C
    Module (ZMod (2^n)) (B n →ₐ[R] C) :=
  letI := M C
  AddCommMonoid.zmodModule (chart_exponent a b c i half smooth n K C)

@[instance_reducible] def chartGroup : AddCommGroup (B n →ₐ[R] C) :=
  letI := M C
  letI := chartModule a b c i half smooth n K C
  Module.addCommMonoidToAddCommGroup (ZMod (2^n))

variable {C}

/-- Postcomposition along a test algebra morphism is linear. -/
def chartLinearMap (g : C →ₐ[R] D) :
    letI := chartGroup a b c i half smooth n K C
    letI := chartModule a b c i half smooth n K C
    letI := chartGroup a b c i half smooth n K D
    letI := chartModule a b c i half smooth n K D
    (B n →ₐ[R] C) →ₗ[ZMod (2^n)] (B n →ₐ[R] D) :=
  letI := chartGroup a b c i half smooth n K C
  letI := chartModule a b c i half smooth n K C
  letI := chartGroup a b c i half smooth n K D
  letI := chartModule a b c i half smooth n K D
  AddMonoidHom.toZModLinearMap _ {
    toFun := g.comp
    map_zero' := post_chartZero a b c i half smooth n g
    map_add' := post_chartAdd a b c i half smooth n K g }

/-- The coordinates of a field-valued section recover its actual torsion
point by a linear equivalence at the same coefficient level. -/
def fieldLayerLinearEquiv :
    letI := chartGroup a b c i half smooth n K L
    letI := chartModule a b c i half smooth n K L
    (B n →ₐ[R] L) ≃ₗ[ZMod (2^n)] TwoLevel (W⁄L).toAffine.Point n := by
  let := twoNeZeroAbove i half L
  let := chartGroup a b c i half smooth n K L
  let := chartModule a b c i half smooth n K L
  let f := chartEvalHom a b c i half smooth n K L L (AlgHom.id R L)
  exact LinearEquiv.ofBijective (f.toZModLinearMap _) (E L n).bijective

end DimensionGrowth.EllipticHalving
