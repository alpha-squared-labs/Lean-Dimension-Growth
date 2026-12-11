/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilIntegralProduct
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleIntegralParameterCoverCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurvePunctureDivision
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleOddCoverCompactTrace
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteFreeDetection

/-! The odd integral pencil cover admits a nonzero scalar trace. Its
arithmetic top-degree vanishing therefore requires only ordinary H² of
a single puncture on the normalization of the entire product. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance (priority := 3000) singlePunctureTwo : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance (priority := 3000) singlePunctureThree : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "D" => fixedSquareDiscriminant (inc m) (inc d) (inc e)
local notation "c" => parameterCompactification κ D
local notation "Y" => modTwoProductCover (inc m) (inc d) (inc e) k
local notation "v" => (Y).hom ≫ (c).j
local notation "H" => sheafCompose (c).Xbar.smallEtaleTopology (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} (c).Xbar.smallEtaleTopology 2
local notation "P" => coverPermutationSheaf (ZMod 2) ((openSite (c).j).obj Y)

/-- For the actual integral pencil cover, the compact scalar evaluations
are jointly injective once the ordinary H² of one puncture vanishes. -/
theorem modTwoProductCover_detected_of_singlePuncture (o : closedPoints (v).normalization)
    (van : Subsingleton (Sheaf.H.{0} (constantModTwoAbelian (curvePuncture o)) 2)) :
    ambientPermutationDetected (c).j (ZMod 2) Y := by
  have : IsIntegral (Y).left := modTwoProductCover_integral k (inc m) (inc d) (inc e)
  have : Finite {x : (c).Xbar // x ∉ Set.range (c).j} := Finite.of_equiv _ (discriminantBoundaryEquiv m d e)
  obtain ⟨T,_,sur,sheet,enumerates⟩ := modTwoProductCoverSheets (inc m) (inc d) (inc e) k
  let deg := integralParameterCover_ambientDegree D Y sur sheet enumerates o van
  obtain ⟨a,z,hz⟩ := modTwoProductCover_ambient_nonzero m d e
  have inj := injective_of_nonzero_modTwo deg (((H).map a).hom) ⟨z,hz⟩
  intro x hx
  exact inj ((hx a).trans (map_zero _).symm)

/-- The top cohomology of the original arithmetic twist vanishes under
the single-puncture criterion on the normalized geometric cover. -/
theorem arithmeticCompactSecond_of_singlePuncture (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] (large : 3 < p) (nt : ψ ≠ 1)
    (o : closedPoints (v).normalization)
    (van : Subsingleton (Sheaf.H.{0} (constantModTwoAbelian (curvePuncture o)) 2)) :
    IsZero (arithmeticCompactGroup m d e ι ψ 2) :=
  arithmeticCompactSecond_of_scalarPermutation m d e ι ψ large nt (modTwoProductCover_detected_of_singlePuncture m d e o van)

end DimensionGrowth.FixedSquareEllipticOpen
