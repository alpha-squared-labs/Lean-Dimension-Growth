/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomPullback
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierGeometricCharacter
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilArithmeticModTwo
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModTwoProductCover

/-! The geometric inverse image of each arithmetic twisted finite dual
agrees with the finite dual on the geometric pencil. At the first
nonzero precision the remaining top-degree criterion is detection on
the product of the nonzero two-torsion and Artin–Schreier covers. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleLinearHom ArtinSchreierTwist EtaleCompactSections
  ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "πU" => pencilOpenProjection m d e
local notation "C" => parameterCompactification κ (fixedSquareDiscriminant (inc m) (inc d) (inc e))
local notation "D" n:arg => torsionTwistedDual m d e n k
local notation "Dg" n:arg => torsionTwistedDual (inc m) (inc d) (inc e) n k

/-- The two actual twisted sheaves at every single finite precision
are compared by pulling back the evaluation pairing of the internal
Hom, followed by base change of elliptic torsion and of the character line. -/
def geometricTwistedDualIso (n : ℕ) :
    (arithmeticPullback πU (ModuleCat.{0} (Level k n))).obj (D n) ≅ Dg n :=
  let a := geometricExtendedTorsionIso m d e n
  let b := geometricCharacterLineIso m d e n
  let h := extendScalars_rankTwo (algebraMap (ZMod (2^n)) (Level k n)) _ (torsionModuleSheaf_rankTwo m d e n)
  pullbackLinearHomIso πU _ _ h ≪≫ linearHomSheafCongr a b

/-- In each degree the finite-level arithmetic realization is the
compact geometric cohomology with the directly constructed coefficients. -/
def geometricArithmeticCompactLevelEquiv (n j : ℕ) :
    ↑(arithmeticCompactLevel m d e n j) ≃ₗ[Integral k]
      compactIntegralLevel k (inc m) (inc d) (inc e) C n j :=
  arithmeticCompactLevelEquiv m d e n j (geometricTwistedDualIso m d e n)

/-- The arithmetic compact top group, with its already constructed
Frobenius, vanishes if constant-coefficient top classes on the single
indicated geometric product cover are detected by its global forms. -/
theorem arithmeticCompactSecond_of_productCover (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] (large : 3 < p) (nt : ψ ≠ 1)
    (detect : compactTopDetected (C).j (coverPermutationSheaf (Level k 1)
      (modTwoProductCover (inc m) (inc d) (inc e) k))) :
    IsZero (arithmeticCompactGroup m d e ι ψ 2) := by
  obtain ⟨z,hz⟩ := exists_root k (GenericPoint κ) (algebraMap (RatFunc κ) _ RatFunc.X)
  have odd : ringChar k ≠ 2 := (ringChar.eq k p) ▸ (by omega)
  exact arithmeticCompactSecond_of_modTwoComparison m d e ι ψ hz large nt (geometricTwistedDualIso m d e 1)
    (modTwoDetection_of_productCover (inc m) (inc d) (inc e) k (C) odd detect)

end DimensionGrowth.FixedSquareEllipticOpen
