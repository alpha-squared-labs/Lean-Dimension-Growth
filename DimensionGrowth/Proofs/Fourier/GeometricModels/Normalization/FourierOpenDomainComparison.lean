/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricConstructiblePhaseRank
import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientEpimorphisms

/-! Comparison on a locus open in its affine closure. The adjunction
counit compares the entire finite-coefficient diagram on this locus,
including all transition maps. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Topology
namespace DimensionGrowth
open EtaleCompactSections EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- An étale module sheaf whose geometric stalks vanish off an open is
the extension by zero of its restriction. The isomorphism is the counit. -/
theorem Fourier.openCounit_isIso {V X : Scheme.{0}} (j : V ⟶ X) [IsOpenImmersion j]
    {R : Type} [CommRing R] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (off : ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ X), p default ∉ Set.range j →
      IsZero ((Scheme.pointSmallEtale p).sheafFiber.obj F)) :
    IsIso ((extensionByZeroAdjunction (R := R) j).counit.app F) := by
  apply (EtaleLinearHom.geometricStalks_conservative.isIso_iff _).mpr
  intro x
  let p := geometricPoint x
  by_cases inside : p default ∈ Set.range j
  · exact localization_interior_isIso j F p inside
  · exact IsZero.isIso (extensionByZero_geometricBoundary j ((etaleModuleOpenRestriction j R).obj F) p inside)
      (off _ p inside) _

namespace ConstructiblePhaseModel
variable {k : Type} [Field k] {n : ℕ} {S : Set (Vec (Alg k) n)} {v : Vec (Alg k) n → Alg k}
variable (M : ConstructiblePhaseModel (k := k) S v)
local notation "Λ" => Integral k
local notation "X" => Spec (.of (fourierComponentRing S))
local notation "Sh" => Sheaf (X).smallEtaleTopology (ModuleCat.{0} Λ)

/-- On an open domain the counit is a natural isomorphism on the
original cut functor, before applying cohomology or taking a limit. -/
def cut_openCounit (h : IsOpen M.locus) :
    M.cut ⋙ etaleModuleOpenRestriction M.interiorOpen.ι Λ ⋙ extensionByZero M.interiorOpen.ι Λ ≅ M.cut := by
  let j := M.interiorOpen.ι
  let adj := extensionByZeroAdjunction (R := Λ) j
  let f := Functor.whiskerLeft M.cut adj.counit
  have each (F : Sh) : IsIso (f.app F) := by
    apply Fourier.openCounit_isIso j (M.cut.obj F)
    intro Ω _ _ p outside
    apply (M.cut_stalks F Ω p).2
    intro inside
    apply outside
    rw [Scheme.Opens.range_ι]
    change p default ∈ interior M.locus
    rwa [h.interior_eq]
  let iso := NatIso.ofComponents (fun F ↦ asIso (f.app F)) (fun {F G} a ↦ f.naturality a)
  exact iso ≪≫ Functor.rightUnitor M.cut

/-- At each original coefficient level the cut sheaf on a locally
closed phase equals extension by zero of the original sheaf restricted
to the open in its affine closure. -/
def cut_openLevel (h : IsOpen M.locus) (F : Sh) :
    M.cut.obj F ≅ (extensionByZero M.interiorOpen.ι Λ).obj ((etaleModuleOpenRestriction M.interiorOpen.ι Λ).obj F) := by
  let j := M.interiorOpen.ι
  have inside : Set.range j ⊆ M.locus := by
    rw [Scheme.Opens.range_ι]
    exact interior_subset
  let res := arithmeticPullbackOpenRestriction (ModuleCat.{0} Λ) j
  let restrict := (res.app (M.cut.obj F)).symm ≪≫ (M.cut_restriction j inside F).some ≪≫ res.app F
  exact ((M.cut_openCounit h).app F).symm ≪≫ (extensionByZero j Λ).mapIso restrict

end ConstructiblePhaseModel
end DimensionGrowth
