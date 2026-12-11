/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityTatePunctureCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierBoundaryEquivariance

/-! Equivariance of compact-to-ordinary restriction for the actual extension
by zero of arbitrary abelian coefficients across a preserved open immersion. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
local notation "Ab" => AddCommGrpCat.{0}
local notation "D" => forget₂ (ModuleCat.{0} ℤ) Ab
local notation "A" => sheafCompose X.smallEtaleTopology (D)
variable (a : X ≅ X) (pres : ∀ x, x ∈ Set.range j ↔ a.hom x ∈ Set.range j)
local notation "P" => isoRestriction a Ab
local notation "c" => isoRestrictionConstant a Ab (AddCommGrpCat.of (ULift.{0} ℤ))
variable (F : Sheaf X.smallEtaleTopology Ab) (e : (isoRestriction a AddCommGrpCat.{0}).obj F ≅ F)
local notation "L" => openLocalization j (integralModel F)
local notation "S" => (L).map (A)
local notation "middle" => (P).mapIso (integralModelIso F) ≪≫ e ≪≫ (integralModelIso F).symm

include pres e

/-- Pull the localization sequence back along an automorphism lifting the
given map on the ambient coefficient sheaf. -/
def abelianLocalizationPullbackIso : (S).map (P) ≅ (S) := by
  let h := EtaleLinearHom.shortExact_underlyingAbelian L (openLocalization_shortExact j (integralModel F))
  apply localizationIsoOfCrossZero (h.map_of_exact (P)) h middle
  all_goals
    apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyFaithful Ab).map_injective
    rintro ⟨_,⟨x⟩⟩
    let s := geometricPoint x
    let Φ := Scheme.pointSmallEtale s
    let Ψ := Scheme.pointSmallEtale (s ≫ a.hom)
    let stalk (G : Sheaf X.smallEtaleTopology Ab) :=
      Φ.sheafFiber.mapIso ((arithmeticPullbackOpenRestriction Ab a.hom).app G).symm ≪≫
        (arithmeticPullbackStalk a.hom Ab s).app G
    have transported : s default ∈ Set.range j ↔ (s ≫ a.hom) default ∈ Set.range j := pres _
    have outsideZero {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ X)
        (hp : p default ∉ Set.range j) : IsZero ((Scheme.pointSmallEtale p).sheafFiber.obj (S).X₁) :=
      ((D).map_isZero (extensionByZero_geometricBoundary j (openIntegralModel j F) p hp)).of_iso
        (((Scheme.pointSmallEtale p).sheafFiberCompIso (D)).app (L).X₁)
    have insideZero {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ X)
        (hp : p default ∈ Set.range j) : IsZero ((Scheme.pointSmallEtale p).sheafFiber.obj (S).X₃) :=
      ((D).map_isZero (openLocalization_zero_on_open j p (integralModel F) hp)).of_iso
        (((Scheme.pointSmallEtale p).sheafFiberCompIso (D)).app (L).X₃)
  · by_cases inside : s default ∈ Set.range j
    · exact (insideZero s inside).eq_of_tgt _ _
    · exact ((outsideZero (s ≫ a.hom) (fun h ↦ inside (transported.mpr h))).of_iso (stalk (S).X₁)).eq_of_src _ _
  · by_cases inside : s default ∈ Set.range j
    · exact ((insideZero (s ≫ a.hom) (transported.mp inside)).of_iso (stalk (S).X₃)).eq_of_tgt _ _
    · exact (outsideZero s inside).eq_of_src _ _

local notation "v" => (abelianLocalizationPullbackIso j a pres F e).hom

theorem abelianLocalizationPullback_inclusion :
    (v).τ₁ ≫ punctureInclusion j F = (P).map (punctureInclusion j F) ≫ e.hom := by
  let i := integralModelIso F
  have square : (v).τ₁ ≫ (S).f = (P).map (S).f ≫ (middle).hom := (v).comm₁₂
  change (v).τ₁ ≫ (S).f ≫ i.hom = (P).map ((S).f ≫ i.hom) ≫ e.hom
  rw [← Category.assoc,square,Functor.map_comp,Category.assoc,Category.assoc]
  simp [i]

/-- Ordinary geometric pullback on the extended compact coefficient object,
followed by the canonical identification of this extension with itself. -/
def compactCohomologyPullback (n : ℕ) : compactCohomology j (openIntegralModel j F) n →+
    compactCohomology j (openIntegralModel j F) n :=
  (Sheaf.H.map (v).τ₁ n).comp (Sheaf.H.pullback (P) (c) (S).X₁ n)

theorem punctureInclusion_compactPullback (n : ℕ) (z : compactCohomology j (openIntegralModel j F) n) :
    Sheaf.H.map (punctureInclusion j F) n (compactCohomologyPullback j a pres F e n z) =
      Sheaf.H.map e.hom n (Sheaf.H.pullback (P) (c) F n (Sheaf.H.map (punctureInclusion j F) n z)) := by
  change Sheaf.H.map _ n (Sheaf.H.map _ n _) = _
  rw [← Sheaf.H.map_comp_apply,abelianLocalizationPullback_inclusion,Sheaf.H.map_comp_apply,
    Sheaf.H.pullback_naturality]
  rfl

end DimensionGrowth.EndpointOrthogonality
