/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleModuleSections
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionPointModules
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionAlgebraTransition
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionModuleFrames

/-! The finite torsion module sheaf on the discriminant open. Its
transition is a morphism of sheaves with reduction of coefficients,
induced on sections by the transition of the finite étale algebras. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry WeierstrassCurve
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open DimensionGrowth.EllipticArtinSchreier (TwoLevel doubleAdd)
open scoped Classical WeierstrassCurve
namespace DimensionGrowth.EllipticHalving

variable {R : Type} [CommRing R] [IsDomain R] (a b c i : R) (half : 2*i=1)
  (smooth : (curve a b c).IsElliptic) (n : ℕ)
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosedIn R K]

local notation "B" => fullAlgebra a b c i half smooth
local notation "δ" => fullTransitionAlgebra a b c i half smooth
local notation "W" => curve a b c
local notation "ev" => chartEval a b c i half smooth

/-- The algebra-valued points with the elliptic addition and its scalar action. -/
abbrev chartPointModules : AffineEtaleStalk.PointModules R (B n) (ZMod (2^n)) where
  obj C :=
    letI := chartGroup a b c i half smooth n K C
    letI := chartModule a b c i half smooth n K C
    ModuleCat.of (ZMod (2^n)) (B n →ₐ[R] C)
  coord _ := Equiv.refl _
  post {C D} g :=
    letI := chartGroup a b c i half smooth n K C
    letI := chartModule a b c i half smooth n K C
    letI := chartGroup a b c i half smooth n K D
    letI := chartModule a b c i half smooth n K D
    ModuleCat.ofHom (chartLinearMap a b c i half smooth n K g.hom)
  natural _ _ := rfl

local notation "P" j => chartPointModules a b c i half smooth j K
variable {C : Type} [CommRing C] [Algebra R C]

theorem chartEval_transition (L : Type) [Field L] [Algebra R L] (q : C →ₐ[R] L) (x : B (n+1) →ₐ[R] C) :
    ev n L q (x.comp (δ n)) = doubleAdd _ n (ev (n+1) L q x) :=
  letI := twoNeZeroAbove i half L
  fieldLayer_transition a b c i half smooth L n (q.comp x)

def levelReduction : ZMod (2^(n+1)) →+* ZMod (2^n) :=
  ZMod.castHom (pow_dvd_pow 2 n.le_succ) _

def chartTransitionHom (C : CommAlgCat.{0} R) :
    (P (n+1)).obj C ⟶ (ModuleCat.restrictScalars.{0} (levelReduction n)).obj ((P n).obj C) := by
  letI := chartGroup a b c i half smooth (n+1) K C
  letI := chartModule a b c i half smooth (n+1) K C
  letI := chartGroup a b c i half smooth n K C
  letI := chartModule a b c i half smooth n K C
  letI := Module.compHom (B n →ₐ[R] C) (levelReduction n)
  let f : (B (n+1) →ₐ[R] C) →+ (B n →ₐ[R] C) := {
    toFun := fun x ↦ x.comp (δ n)
    map_zero' := chartEval_ext a b c i half smooth n fun L _ _ q ↦ by
      change ev n L q ((chartZero a b c i half smooth (n+1) C).comp (δ n)) =
        ev n L q (chartZero a b c i half smooth n C)
      rw [chartEval_transition,chartEval_zero,map_zero,chartEval_zero]
    map_add' x y := chartEval_ext a b c i half smooth n fun L _ _ q ↦ by
      change ev n L q ((chartAdd a b c i half smooth (n+1) K x y).comp (δ n)) =
        ev n L q (chartAdd a b c i half smooth n K (x.comp (δ n)) (y.comp (δ n)))
      simp only [chartEval_transition,chartEval_add,map_add] }
  exact ModuleCat.ofHom (X := B (n+1) →ₐ[R] C) (Y := B n →ₐ[R] C) (f.toZModLinearMap (2^(n+1)))

/-- On the entire small étale site the transition on sections is
precomposition with the actual doubling algebra map. -/
def torsionTransitionPresheaf :
    (P (n+1)).presheaf ⟶ (P n).presheaf ⋙ ModuleCat.restrictScalars.{0} (levelReduction n) where
  app U := chartTransitionHom a b c i half smooth n K (AffineEtaleStalk.sectionAlgebra R U.unop)
  naturality {U V} g := by ext x; rfl

local notation "J" => Scheme.smallEtaleTopology (Spec (CommRingCat.of R))

def torsionModuleTransition :
    (P (n+1)).moduleSheaf ⟶ (sheafCompose J (ModuleCat.restrictScalars.{0} (levelReduction n))).obj (P n).moduleSheaf :=
  let e := torsionTransitionPresheaf a b c i half smooth n K ≫
    Functor.whiskerRight (toSheafify J (P n).presheaf) (ModuleCat.restrictScalars.{0} (levelReduction n))
  ⟨sheafifyLift J e ((sheafCompose J (ModuleCat.restrictScalars.{0} (levelReduction n))).obj (P n).moduleSheaf).property⟩

theorem torsionModuleTransition_unit :
    toSheafify J (P (n+1)).presheaf ≫ (torsionModuleTransition a b c i half smooth n K).hom =
      torsionTransitionPresheaf a b c i half smooth n K ≫
        Functor.whiskerRight (toSheafify J (P n).presheaf) (ModuleCat.restrictScalars.{0} (levelReduction n)) :=
  toSheafify_sheafifyLift _ _ _

end DimensionGrowth.EllipticHalving

namespace DimensionGrowth.FixedSquareEllipticOpen
variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "A" => Ring m d e
local notation "W" => equation m d e

instance parameterRing_integrallyClosed : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A
  (Submonoid.powers (fixedSquareDiscriminant m d e))
  (powers_le_nonZeroDivisors_of_noZeroDivisors (discriminant_ne_zero m d e))

abbrev torsionPointModules (n : ℕ) :=
  EllipticHalving.chartPointModules (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
    (halfScalar_spec m d e) (normalizedElliptic m d e) n (FractionRing A)

/-- The actual finite coefficient sheaf on the parameter open. -/
abbrev torsionModuleSheaf (n : ℕ) := (torsionPointModules m d e n).moduleSheaf

abbrev torsionModuleReduction (n : ℕ) :
    torsionModuleSheaf m d e (n+1) ⟶ (sheafCompose (Spec (CommRingCat.of A)).smallEtaleTopology
      (ModuleCat.restrictScalars.{0} (EllipticHalving.levelReduction n))).obj (torsionModuleSheaf m d e n) :=
  EllipticHalving.torsionModuleTransition (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
    (halfScalar_spec m d e) (normalizedElliptic m d e) n (FractionRing A)

end DimensionGrowth.FixedSquareEllipticOpen
