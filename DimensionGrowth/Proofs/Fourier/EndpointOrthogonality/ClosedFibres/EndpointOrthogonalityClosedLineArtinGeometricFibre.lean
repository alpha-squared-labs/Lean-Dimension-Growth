/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineArtinPoints
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineParameterRestriction

/-! The compact higher image on a branch of a finite geometric parameter
scheme, identified with the actual higher image on its residue field for
arbitrary coefficient rings. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K S : Type) [Field K] [IsAlgClosed K] [CommRing S] [Algebra K S]
  [FiniteDimensional K S] (R : Type) [CommRing R]
local notation "B" L:arg => Spec (.of L)
local notation "M" => ModuleCat.{0} R
local notation "Lₓ" x:arg => Localization.AtPrime ((x : PrimeSpectrum S).asIdeal)
local notation "t" x:arg => Spec.map (CommRingCat.ofHom (algebraMap S (Lₓ x)))
local notation "ε" x:arg => closedLineArtinBranch_augmentation K S x
local notation "i" x:arg => Spec.map (CommRingCat.ofHom (ε x).toRingHom)
local notation "r" x:arg => Spec.map (CommRingCat.ofHom (algebraMap K (Lₓ x)))
local notation "a" x:arg => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K (Lₓ x))))
local notation "p" x:arg => closedLineArtinPoint K S x
local notation "π" L:arg => standardCompactLineProjection L
local notation "T" => standardLineProjectiveCompactification K
local notation "W" L:arg => standardLineBaseCompactification K L (T)
local notation "pb" v:arg => arithmeticPullback v M
local notation "H" C':arg d:arg => chartCompactHigherImage C' R d
local notation "Φ" s:arg => (Scheme.pointSmallEtale s).sheafFiber (A := M)
variable (G : Sheaf (Spec (.of S)).smallEtaleTopology (ModuleCat.{0} R)) (x : PrimeSpectrum S)
local notation "G₁" => (pb (t x)).obj G
local notation "G₀" => (pb (i x)).obj (G₁)
local notation "F" C':arg L:arg G':arg d:arg => (H C' d).obj ((pb (π L)).obj G')

private def branchRetract : (pb (r x)).obj (G₀) ≅ (G₁) := by
  letI := nilAugmentation_closed K (Lₓ x) (ε x)
  letI := nilAugmentation_surjective K (Lₓ x) (ε x) (closedLineArtinBranch_nil K S x)
  let e := splitThickeningPushEquivalence (i x) (r x) (nilAugmentation_section K (Lₓ x) (ε x)) R
  let h := ((etaleBaseChange (i x)).sheafAdjunctionContinuous M _ _).leftAdjointUniq e.symm.toAdjunction
  exact (pb (r x)).mapIso (h.app (G₁)) ≪≫ (splitThickeningPullbackIso (i x) (r x)
    (nilAugmentation_section K (Lₓ x) (ε x)) R).app _ ≪≫ e.counitIso.app _

private def branchHigher (d : ℕ) : (pb (r x)).obj (F (T) K (G₀) d) ≅ F (W (Lₓ x)) (Lₓ x) (G₁) d := by
  letI := nilAugmentation_closed K (Lₓ x) (ε x)
  letI := nilAugmentation_surjective K (Lₓ x) (ε x) (closedLineArtinBranch_nil K S x)
  let h := (arithmeticPullbackSquare M (π K) (r x) (a x) (π (Lₓ x))
    (TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial K (Lₓ x)).w).app (G₀) ≪≫
    (pb (π (Lₓ x))).mapIso (branchRetract K S R G x)
  let e := (extensionByZeroArithmeticIso (standardLineOpenCartesian K (Lₓ x) (T)) R).app _ ≪≫
    (extensionByZero (W (Lₓ x)).j R).mapIso h
  exact splitThickeningHigherIso (i x) (r x) (nilAugmentation_section K (Lₓ x) (ε x)) R (T).p _ d ≪≫
    ((EtaleBaseChange.push (W (Lₓ x)).p R).rightDerived d).mapIso e

/-- Stalk of the global compact image equals the geometric line integral of
the actual residual sheaf restricted to the branch's geometric point. -/
@[no_expose] def closedLineArtinHigher_geometricFibre (d : ℕ) :
    (Φ (p x)).obj (F (W S) S G d) ≅ (Φ (𝟙 (B K))).obj (F (T) K ((pb (p x)).obj G) d) := by
  have : IsOpenImmersion (t x) := (closedLineArtinBranch_geometry K S x).1
  let e := (arithmeticPullbackStalk (r x) M (i x)) ≪≫
    eqToIso (congrArg (fun s : B K ⟶ B K ↦ (Φ s)) (nilAugmentation_section K (Lₓ x) (ε x)))
  exact ((arithmeticPullbackStalk (t x) M (i x)).app _).symm ≪≫
    (Φ (i x)).mapIso (closedLineResidual_etaleRestriction K S (Lₓ x) (T) R G d) ≪≫
    (Φ (i x)).mapIso (branchHigher K S R G x d).symm ≪≫ e.app _ ≪≫
    (Φ (𝟙 (B K))).mapIso ((H (T) d).mapIso ((pb (π K)).mapIso ((arithmeticPullbackComp M (i x) (t x)).app G).symm))

/-- On a geometric field the stalk of a point restriction recovers the
original stalk of the residual parameter sheaf. -/
def closedLineArtin_geometricResidual :
    (Φ (𝟙 (B K))).obj ((pb (p x)).obj G) ≅ (Φ (p x)).obj G := by
  let e := arithmeticPullbackStalk (p x) M (𝟙 (B K)) ≪≫
    eqToIso (congrArg (fun s : B K ⟶ B S ↦ (Φ s)) (Category.id_comp (p x)))
  exact e.app G

end DimensionGrowth.EndpointOrthogonality
