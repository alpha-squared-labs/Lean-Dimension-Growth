/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactPermutationExtension
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePencilBoundaryLocalization
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilGeometricTwistedDual

/-! A criterion on the single complete parameter line: the compact
product-cover test is equivalent to detection by all maps of the ambient
free sheaf into the ambient constant sheaf. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (R : Type) [CommRing R] (V : U.Etale)
local notation "M" => ModuleCat.{0} R
local notation "A" => ModuleCat.of R R
local notation "Ab" => AddCommGrpCat.{0}
local notation "L" S:arg => (constantSheaf (Scheme.smallEtaleTopology S) M).obj A
local notation "H₂" => sheafCompose X.smallEtaleTopology (forget₂ M Ab) ⋙ Sheaf.functorH.{0} X.smallEtaleTopology 2
local notation "P" => coverPermutationSheaf R V
local notation "E" => extensionByZero j R
local notation "Q" => coverPermutationSheaf R ((openSite j).obj V)

def ambientPermutationDetected : Prop :=
  ∀ x : (H₂).obj Q, (∀ a : Q ⟶ L X, (H₂).map a x = 0) → x = 0

/-- The compact-to-ordinary inclusion for the constant *target* is
enough for equivalence. In particular no compactification upstairs
and no trace map are assumed in either direction. -/
theorem compactTopDetected_iff_ambient
    (injective : Function.Injective (Sheaf.H.map (compactConstantInclusion j A) 2)) :
    compactTopDetected j P ↔ ambientPermutationDetected j R V := by
  let c := constantOpenRestriction j A
  let adj := extensionByZeroAdjunction (R := R) j
  let d : (E).obj (L U) ⟶ L X := (adj.homEquiv _ _).symm c.hom
  let e := openPermutationExtensionIso (R := R) j V
  let F := sheafCompose X.smallEtaleTopology (forget₂ M Ab)
  let aiso := constantUnderlyingAbelian (X := X) A
  have fac : compactConstantInclusion j A = F.map d ≫ aiso.hom := by
    change F.map ((E).map c.hom) ≫ F.map (adj.counit.app _) ≫ aiso.hom = _
    dsimp only [d]
    rw [adj.homEquiv_counit,Functor.map_comp,Category.assoc]
  have inj : Function.Injective ((H₂).map d) := by
    intro x y eq
    apply injective
    rw [fac,Sheaf.H.map_comp_apply,Sheaf.H.map_comp_apply]
    exact congrArg (Sheaf.H.map aiso.hom 2) eq
  refine ⟨?_,compactTopDetected_of_ambientPermutation j V (L X) c.symm⟩
  intro compact x van
  let y := (H₂).map e.inv x
  have zero : y = 0 := by
    apply compact
    intro a
    apply inj
    change (H₂).map d ((H₂).map ((E).map a) ((H₂).map e.inv x)) = (H₂).map d 0
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
    exact (van _).trans ((H₂).map d).hom.map_zero.symm
  exact ((H₂).mapIso e).symm.addCommGroupIsoToAddEquiv.injective
    (zero.trans ((H₂).mapIso e).symm.addCommGroupIsoToAddEquiv.map_zero.symm)

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "Λ" => Level k 1
local notation "C" => parameterCompactification κ (fixedSquareDiscriminant (inc m) (inc d) (inc e))
local notation "Y" => modTwoProductCover (inc m) (inc d) (inc e) k

theorem productCompactDetection_iff_ambient :
    compactTopDetected (C).j (coverPermutationSheaf Λ Y) ↔ ambientPermutationDetected (C).j Λ Y :=
  compactTopDetected_iff_ambient (C).j Λ Y
    (pencilConstantCompactCohomology_bijective m d e (ModuleCat.of Λ Λ) 0).injective

/-- The original top group vanishes once ordinary evaluations on the
geometric projective parameter line detect its indicated ambient classes. -/
theorem arithmeticCompactSecond_of_ambientPermutation (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] (large : 3 < p) (nt : ψ ≠ 1)
    (detect : ambientPermutationDetected (C).j Λ Y) :
    IsZero (arithmeticCompactGroup m d e ι ψ 2) :=
  arithmeticCompactSecond_of_productCover m d e ι ψ large nt ((productCompactDetection_iff_ambient m d e).mpr detect)

end DimensionGrowth.FixedSquareEllipticOpen
