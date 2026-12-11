/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactExcisionScalars
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitFreeSpaceSpecialization
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleFunctor
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactCohomologyExcision

/-! Excision on the actual integral compact coefficient tower when the
open part has trivial additive-group action in two adjacent degrees. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {X : Scheme.{0}}
local notation "Sh" => ModSheaf X R
local notation "Ab" => sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})
local notation "H" d:arg => fourierModuleCohomologyFunctor X R d

/-- The connecting morphism on actual sheaf cohomology commutes with every
coefficient scalar by naturality on the original short exact sequence. -/
private theorem boundary_smul (L : ShortComplex (Sh)) (short : L.ShortExact) (d : ℕ)
    (s : R) (y : moduleCohomology L.X₃ d) :
    Sheaf.H.δ.{0} (shortExact_underlyingAbelian L short) d (d+1) rfl (s • y) =
      s • (show moduleCohomology L.X₁ (d+1) from
        Sheaf.H.δ.{0} (shortExact_underlyingAbelian L short) d (d+1) rfl y) := by
  let T := L.map (Ab)
  let c (F : Sh) := (coefficientEnd F s).asHom
  have comm {F G : Sh} (v : F ⟶ G) : (Ab).map v ≫ c G = c F ≫ (Ab).map v := by
    apply Sheaf.hom_ext
    ext W x
    exact ((v.hom.app W).hom.map_smul s x).symm
  let φ : T ⟶ T := ShortComplex.homMk (c L.X₁) (c L.X₂) (c L.X₃) (comm L.f).symm (comm L.g).symm
  exact Sheaf.H.δ_naturality.{0} d (d+1) rfl _ _ φ y

/-- The map to the boundary quotient uses the canonical localization
epimorphism and is natural at every change of precision. -/
def openBoundaryQuotient (O : X.Opens) :
    𝟭 (Sh) ⟶ constructibleBoundaryFunctor (R := R) O where
  app F := (openLocalization O.ι F).g
  naturality _ _ u := by
    simp [openLocalization,constructibleBoundaryFunctor]

@[simp] theorem openBoundaryQuotient_app (O : X.Opens) (F : Sh) :
    (openBoundaryQuotient (R := R) O).app F = (openLocalization O.ι F).g := rfl

variable {J : Type} [SmallCategory J]
/-- The restriction to the complement induces an isomorphism after taking
the actual integral limit and specialization if the adjacent open groups
are uniformly killed by scalars invertible at that specialization. -/
theorem openExcision_specializes (F : J ⥤ Sh) (O : X.Opens) (d : ℕ) (r s : R)
    (low : ∀ i (x : moduleCohomology (openLocalization O.ι (F.obj i)).X₁ d), r • x = 0)
    (high : ∀ i (x : moduleCohomology (openLocalization O.ι (F.obj i)).X₁ (d+1)), s • x = 0)
    {K : Type} [Field K] (χ : R →+* K) (hr : χ r ≠ 0) (hs : χ s ≠ 0) :
    IsIso ((ModuleCat.extendScalars.{0,0,0} χ).map (lim.map
      (Functor.whiskerRight (Functor.whiskerLeft F (openBoundaryQuotient (R := R) O)) (H d)))) := by
  apply compactExcision_specializes _ r s _ _ χ hr hs
  · intro i x hx
    let L := openLocalization O.ι (F.obj i)
    have ex := shortExact_underlyingAbelian L (openLocalization_shortExact O.ι (F.obj i))
    obtain ⟨z,hz⟩ := Sheaf.H.longSequence_exact₂ ex x hx
    change (cohomologyLinearMap L.f d) z = x at hz
    rw [← hz,← (cohomologyLinearMap L.f d).map_smul,low,map_zero]
  · intro i y
    let L := openLocalization O.ι (F.obj i)
    have ex := shortExact_underlyingAbelian L (openLocalization_shortExact O.ι (F.obj i))
    apply Sheaf.H.longSequence_exact₃.{0} ex _ rfl
    exact (boundary_smul L (openLocalization_shortExact O.ι _) d s y).trans (high i _)

/-- A trivial additive action on the open groups suffices, at every
nontrivial prescribed character of the finite field, even when these
integral open groups themselves are nonzero. -/
theorem openExcision_of_fixedCharacter {k : Type} [Field k] [Fintype k]
    (F : J ⥤ ModSheaf X (Integral k)) (O : X.Opens) (d : ℕ)
    (fixed : ∀ (i : J) (a : k) (m : ℕ), (m = d ∨ m = d+1) →
      ∀ x : moduleCohomology (openLocalization O.ι (F.obj i)).X₁ m, universal k ℤ_[2] a • x = x)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsIso ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).map (lim.map (Functor.whiskerRight
      (Functor.whiskerLeft F (openBoundaryQuotient (R := Integral k) O)) (fourierModuleCohomologyFunctor X (Integral k) d)))) := by
  obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nt
  let r := universal k ℤ_[2] a - 1
  have moved : specialize k ι ψ r ≠ 0 := by
    rw [show r = _ - 1 from rfl,map_sub,map_one,specialize_universal]
    apply sub_ne_zero.mpr
    exact fun eq ↦ ha (by simpa only [twoAdicLift_apply,map_one] using congrArg ι eq)
  apply openExcision_specializes F O d r r _ _ (specialize k ι ψ) moved moved
  · intro i x
    rw [show r = _ - 1 from rfl,sub_smul,one_smul,fixed i a d (Or.inl rfl),sub_self]
  · intro i x
    rw [show r = _ - 1 from rfl,sub_smul,one_smul,fixed i a (d+1) (Or.inr rfl),sub_self]

end DimensionGrowth.EndpointOrthogonality
