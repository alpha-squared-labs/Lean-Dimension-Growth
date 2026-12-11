/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineArtinGeometricFibre

/-! The closed-line shift over finite geometric parameter schemes for the
finite characteristic-two coefficient fields carrying the endpoint characters. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K S Λ : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]
  [CommRing S] [Algebra K S] [FiniteDimensional K S] [Field Λ] [Finite Λ] [CharP Λ 2]
local notation "B" L:arg => Spec (.of L)
local notation "M" => ModuleCat.{0} Λ
local notation "p" x:arg => closedLineArtinPoint K S x
local notation "π" L:arg => standardCompactLineProjection L
local notation "W" => standardLineBaseCompactification K S (standardLineProjectiveCompactification K)
local notation "pb" v:arg => arithmeticPullback v M
local notation "Φ" s:arg => (Scheme.pointSmallEtale s).sheafFiber (A := M)
variable (G : Sheaf (Spec (.of S)).smallEtaleTopology (ModuleCat.{0} Λ))
  (fin : ∀ s : Spec (.of K) ⟶ Spec (.of S),
    Finite (((Scheme.pointSmallEtale s).sheafFiber (A := ModuleCat.{0} Λ)).obj G))
local notation "F" d:arg => (chartCompactHigherImage (W) Λ d).obj ((pb (π S)).obj G)

include fin in
omit [NeZero (2 : K)] [Finite Λ] [CharP Λ 2] in
private theorem finiteDimensionalBranch (x : PrimeSpectrum S) :
    Module.Finite Λ ((Φ (𝟙 (B K))).obj ((pb (p x)).obj G)) := by
  have := fin (p x)
  have := Finite.of_equiv ((Φ (p x)).obj G) (closedLineArtin_geometricResidual K S Λ G x).symm.toLinearEquiv.toEquiv
  exact Module.Finite.of_finite

include fin in
theorem closedLineArtinFieldResidual_higher_off (d : ℕ) (off : d ≠ 2) : IsZero (F d) := by
  have cover : ⋃ x, Set.range (p x) = Set.univ := by
    apply Set.eq_univ_of_forall
    exact fun x ↦ Set.mem_iUnion.mpr ⟨x,default,closedLineArtinPoint_image K S x⟩
  apply (((Scheme.isConservative_pointSmallEtale (closedLineArtinPoint K S) cover).jointlyReflectIsomorphisms M).isZero_iff).mpr
  rintro ⟨_,⟨x⟩⟩
  let := finiteDimensionalBranch K S Λ G fin x
  exact ((Φ (𝟙 (B K))).map_isZero (closedLineResidual_higher_off K Λ ((pb (p x)).obj G) d off)).of_iso
    (closedLineArtinHigher_geometricFibre K S Λ G x d)

/-- The finite-field coefficient sheaf is recovered including its full
linear structure even when its rank varies with the branch. -/
@[no_expose] def closedLineArtinFieldResidual_higher_top : (F 2) ≅ G := by
  apply closedLineArtinPoint_glue K S
  intro x
  letI := finiteDimensionalBranch K S Λ G fin x
  exact closedLineArtinHigher_geometricFibre K S Λ G x 2 ≪≫
    (Φ (𝟙 (B K))).mapIso (closedLineResidual_higher_top K Λ ((pb (p x)).obj G)) ≪≫
    closedLineArtin_geometricResidual K S Λ G x

@[no_expose] def closedLineArtinFieldResidual_compactShift :
    (chartCompactImage (W) Λ).obj ((pb (π S)).obj G) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (B S).smallEtaleTopology M) 2).obj G :=
  boundedRightDerived_single (EtaleBaseChange.push (W).p Λ) _ 2
    (closedLineArtinFieldResidual_higher_top K S Λ G fin) (closedLineArtinFieldResidual_higher_off K S Λ G fin)

end DimensionGrowth.EndpointOrthogonality
