/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzPencilTwistedLineVanishing
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzCompactModuleReduction
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzBinaryCharacterReduction
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzCoefficientResidueCokernel
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientTensorChange
import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSheafBaseChange
import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryCurveCutLevels
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.ParameterProjectiveLineCharts

/-! Lifting Katz's top compact vanishing to the actual twists over rings
of binary-power exponent with finite residue field modulo two. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EtaleSpecialization EtaleLinearHom
attribute [local instance] Sheaf.monoidalCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n r : ℕ} (P : ProjectivePencil k n r)
local notation "Y" => Spec (.of (Polynomial k))
local notation "x" => (Polynomial.X : Polynomial k)
local notation "et" => (ArtinSchreierTwist.finiteEtale_fibre k (Polynomial k) (x)).1
local notation "T" i:arg m:arg => (directImageTower 2 P.projection i).obj (op m)

/-- The linear character twist of the actual finite-precision proper direct
image, now over the given integral coefficient algebra. -/
@[expose] def finiteTwistedSheaf (i level : ℕ) (R : Type) [CommRing R] [Algebra ℤ_[2] R]
    (θ : AddChar k R) : ModSheaf (Y) R :=
  (extendCoeff (Y) (algebraMap ℤ_[2] R)).obj (T i level) ⊗ ArtinSchreierTwist.characterSheaf (x) (et) θ

variable {R : Type} [CommRing R] [Algebra ℤ_[2] R]
local notation "I" => Ideal.span ({(2:R)} : Set R)
local notation "S" => R ⧸ (I)
local notation "q" => algebraMap R (S)
local notation "red" θ:arg => (q).toMonoidHom.compAddChar θ
variable [maximal : Ideal.IsMaximal (Ideal.span ({(2:R)} : Set R))]
local instance : Field (S) := Ideal.Quotient.field (I)
local instance : CharP (S) 2 := CharP.charP_iff_prime_eq_zero Nat.prime_two |>.mpr (by
  change (Ideal.Quotient.mk (I)) (2:R) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))

/-- The quotient by two of the twisted sheaf on the arithmetic line is
the previously constructed residual twist at that same precision. -/
def finiteTwistedSheaf_cokernelTwo (i level : ℕ) (θ : AddChar k R) :
    cokernel (2 • 𝟙 (P.finiteTwistedSheaf i level R θ)) ≅
      (restrictCoeff (Y) (q)).obj (P.residualTwistedSheaf i (S) (red θ) level) := by
  let F := P.finiteTwistedSheaf i level R θ
  let G := P.residualTwistedSheaf i (S) (red θ) level
  let r₂ := ((ZMod.castHom (by decide : 2 ∣ 2) (S)).comp (PadicInt.toZMod (p := 2)))
  let e := extendCoeffComposite (algebraMap ℤ_[2] R) (q) (T i level) ≪≫
    eqToIso (congrArg (fun h ↦ (extendCoeff (Y) h).obj (T i level)) (binaryRingHom_unique _ r₂))
  let w := ArtinSchreierTwist.changeCharacterSheaf (q) (x) (et) θ (red θ) (fun _ ↦ rfl)
  have : IsIso (extendSheafMap (q) w) := ArtinSchreierTwist.characterBaseChange_isIso _ _ _ _ _ _
  let b : (extendCoeff (Y) (q)).obj F ≅ G :=
    extendCoeffTensor _ _ _ ≪≫ (e ⊗ᵢ asIso (extendSheafMap (q) w))
  let v := (coeffAdj (Y) (q)).homEquiv F G b.hom
  have eq : extendSheafMap (q) v = b.hom :=
    ((coeffAdj (Y) (q)).homEquiv F G).injective (coeffAdj_extendSheafMap (q) v)
  have : IsIso (extendSheafMap (q) v) := eq ▸ b.isIso_hom
  exact cokernelOfCoefficientReduction 2 v

end DimensionGrowth.Katz.ProjectivePencil
