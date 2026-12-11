/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineOrientationCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiCyclicTower
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierGeometricFactor

/-! The degree-two geometric compact cohomology of the affine line, with all
reductions of the integral character order. The basis is noncanonical. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {O : Type} [CommRing O] (I : Ideal O)
local notation "Q" n:arg => O ⧸ I^n
local notation "mk" n:arg => Ideal.Quotient.mk (I^n)
local notation "reg" R:arg => ModuleCat.of R (ULift.{1} R)
local notation "res" f:arg => ModuleCat.restrictScalars.{1} f

def orientationCoefficientMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    reg A ⟶ (res f).obj (reg B) :=
  ModuleCat.ofHom (Y := ((res f).obj (reg B))) {
    toFun := fun x ↦ ULift.up (f x.down)
    map_add' := fun x y ↦ congrArg ULift.up (map_add f x.down y.down)
    map_smul' := fun a x ↦ congrArg ULift.up (map_mul f a x.down) }

def orientationReduction {m n : ℕ} (h : m ≤ n) :
    (res (mk n)).obj (reg (Q n)) ⟶ (res (mk m)).obj (reg (Q m)) :=
  let f := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) h)
  (res (mk n)).map (orientationCoefficientMap f) ≫
    (ModuleCat.restrictScalarsComp'App (mk n) f (mk m) rfl (reg (Q m))).inv

/-- The coefficient diagram over the common ring with the ordinary quotient maps. -/
def orientationCoefficients : ℕᵒᵖ ⥤ ModuleCat.{1} O where
  obj i := (res (mk i.unop)).obj (reg (Q i.unop))
  map f := orientationReduction I f.unop.le
  map_id i := by
    ext ⟨x⟩
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_comp f g := by
    ext ⟨x⟩
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

variable (L : Type) [Field L] [Fintype L] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra L Ω]
    (j : CompactificationOf (Over.mk (affineLineStructureMap L)))
local notation "H" i:arg => affineConstantCohomology L Ω j O i
local notation "D" => orientationCoefficients I
variable [∀ n : ℕ, Finite (O ⧸ I^n)] (unit : ∀ n : ℕ, IsUnit (Fintype.card L : O ⧸ I^n))

include unit in
/-- All quotient maps induce surjections in degree two. -/
theorem orientationReduction_surjective {i j' : ℕᵒᵖ} (f : i ⟶ j') :
    Function.Surjective (((D) ⋙ H 2).map f) := by
  let t := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) f.unop.le)
  let u := orientationCoefficientMap t
  have sur : Function.Surjective u := fun x ↦ by
    obtain ⟨a,ha⟩ := Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (I := I) f.unop.le) x.down
    exact ⟨ULift.up a,congrArg ULift.up ha⟩
  have : Finite ↑(reg (Q i.unop)) := inferInstanceAs (Finite (ULift.{1} (Q i.unop)))
  let e := ModuleCat.restrictScalarsComp'App (mk i.unop) t (mk j'.unop) rfl (reg (Q j'.unop))
  change Function.Surjective ((H 2).map ((res (mk i.unop)).map u ≫ e.inv))
  rw [Functor.map_comp]
  exact ((H 2).mapIso e.symm).toLinearEquiv.surjective.comp
    (affineConstant_restricted_surjective L Ω j (mk i.unop) (unit i.unop) u sur)

include unit in
/-- One choice of geometric orientation identifies all top cohomology
groups with their coefficient ring, compatibly under all reductions. -/
def affineOrientationTowerIso : (D) ≅ (D) ⋙ H 2 := by
  let x (i : ℕᵒᵖ) : (D).obj i := ULift.up (1 : Q i.unop)
  have gen (i) : Function.Surjective (fun a : O ↦ a • x i) := fun y ↦ by
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective y.down
    exact ⟨a,congrArg ULift.up ((mul_one _).trans ha)⟩
  have compat {i j' : ℕᵒᵖ} (f : i ⟶ j') : (D).map f (x i) = x j' :=
    congrArg ULift.up (map_one (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) f.unop.le)))
  let (i : ℕᵒᵖ) : Finite ((D).obj i) := inferInstanceAs (Finite (ULift.{1} (Q i.unop)))
  exact finiteCyclicTowerIso (D) _ x gen compat
    (fun i ↦ affineConstant_restricted_rankOne L Ω j (mk i.unop) (unit i.unop))
    (fun f ↦ orientationReduction_surjective I L Ω j unit f)

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
variable [Algebra k L]
local notation "order" => ↥(characterOrder ι ψ)
local notation "twoIdeal" => Ideal.span ({(2 : order)} : Set order)

/-- The geometric orientation tower for precisely the finite character
orders used in multiplier elimination, including the zero precision. -/
def multiplierOrientationTowerIso (odd : ringChar k ≠ 2) :
    orientationCoefficients (twoIdeal) ≅ orientationCoefficients (twoIdeal) ⋙
      affineConstantCohomology L Ω j (order) 2 :=
  letI (n : ℕ) : Finite ((order) ⧸ (twoIdeal)^n) := characterOrderLevel_finite ι ψ n
  affineOrientationTowerIso (twoIdeal) L Ω j (fun n ↦ orderTraceLevel_cardUnit ι ψ L n odd)

end DimensionGrowth.BettiPhaseGraph
