/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiDerivedCoordinateRanks
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierSignedTower
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompactSupportFiniteness

/-! Evaluate the compact comparison at the geometric point, take the
inverse limit of the original diagrams, and specialize to the character field. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance {R : Type} [CommRing R] : HasLimitsOfShape ℕᵒᵖ (ModuleCat.{1} R) :=
  (ModuleCat.hasLimitsOfSize.{0,0,1,0} (R := R)).has_limits_of_shape ℕᵒᵖ
local notation "Mod" R:arg X:arg => EtaleModules.{0,0} R X
local notation "single" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)

/-- Evaluating compact cohomology sheaves over a separably closed field gives the compact cohomology modules naturally. -/
@[no_expose] def geometricCompactDegreeModuleIso (R Ω : Type) [CommRing R] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of Ω))
    (j : CompactificationOf (Over.mk f)) (q : ℤ) :
    (single) ⋙ compactlySupportedCohomologyGroup.{0,0} Ω f j R q ≅
      multiplierCompactDegree R f j q ⋙ etaleModuleGlobalSections.{0,0} R (Spec (.of Ω)) := by
  let Γ := etaleModuleGlobalSections.{0,0} R (Spec (.of Ω))
  have : Γ.IsEquivalence := isEquivalence_etaleModuleGlobalSections_of_isSepClosed.{0,0} R Ω
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} R) q
  let e := Functor.isoWhiskerRight Γ.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus H ≪≫
    Functor.isoWhiskerLeft DerivedCategory.Plus.ι (Γ.mapDerivedCategoryHomologyIso q)
  exact Functor.isoWhiskerLeft ((single) ⋙ derivedLowerShriek.{0,0} f j R) e

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Fχ" => ↥(characterCoefficientField ι ψ)
local notation "base" Ω:arg => Spec (CommRingCat.of Ω)

/-- The rank after taking the inverse limit and extending to the
character field, computed from Stacks' module-valued compact groups. -/
@[no_expose] def multiplierCompactOrderRank {Ω : Type} [Field Ω] {X : Scheme.{0}}
    (f : X ⟶ base Ω)
    (j : CompactificationOf (Over.mk f)) (d : ℤ) (T : ℕᵒᵖ ⥤ Mod (O) X) :=
  Module.finrank (Fχ) ((ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)).obj
    (limit (T ⋙ (single) ⋙ compactlySupportedCohomologyGroup.{0,0} Ω f j (O) d)))

/-- An isomorphism of absolute compact sheaf diagrams over a geometric
point preserves the actual character-field ranks after the inverse limit. -/
theorem multiplierCompactOrderRank_congr {Ω : Type} [Field Ω] [IsSepClosed Ω] {X Z : Scheme.{0}}
    (f : X ⟶ base Ω) (g : Z ⟶ base Ω)
    (jx : CompactificationOf (Over.mk f)) (jz : CompactificationOf (Over.mk g))
    (dx dz : ℤ) (T : ℕᵒᵖ ⥤ Mod (O) X) (V : ℕᵒᵖ ⥤ Mod (O) Z)
    (e : T ⋙ multiplierCompactDegree (O) f jx dx ≅ V ⋙ multiplierCompactDegree (O) g jz dz) :
    multiplierCompactOrderRank ι ψ f jx dx T = multiplierCompactOrderRank ι ψ g jz dz V := by
  let Γ := etaleModuleGlobalSections.{0,0} (O) (base Ω)
  let a := Functor.isoWhiskerLeft T (geometricCompactDegreeModuleIso (O) Ω f jx dx)
  let b := Functor.isoWhiskerLeft V (geometricCompactDegreeModuleIso (O) Ω g jz dz)
  let limIso := HasLimit.isoOfNatIso (a ≪≫ Functor.isoWhiskerRight e Γ ≪≫ b.symm)
  exact ((ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)).mapIso limIso).toLinearEquiv.finrank_eq

/-- For small coefficient diagrams and the project compactification this
is precisely its original rank after specialization. -/
theorem orderSystemRank_eq_multiplierRank {Ω : Type} [Field Ω] {X : Scheme.{0}} {f : X ⟶ base Ω}
    (C : TauCeti.Compactification f) (d : ℕ) (T : ℕᵒᵖ ⥤ EtaleLinearHom.ModSheaf X (O)) :
    orderSystemRank ι ψ C.j d T = multiplierCompactOrderRank ι ψ f (EndpointOrthogonality.stacksCompactification C) d
      (T ⋙ sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))) := by
  exact orderSystemRank_eq_derived ι ψ C d T

open Stacks.ArtinSchreier MonoidalCategory
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
variable (L : Type) [Field L] [Fintype L] [Algebra k L] (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin L)).obj (cover L (Polynomial L) Polynomial.X))
    (j₀ : CompactificationOf (Over.mk (affineLineStructureMap L))) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (S : CommAlgCat.{0} L) (v : Ω →ₐ[L] S)
    (r : ℕ) (a : Fin r → S) (b : S)
local notation "A" => ↥(multiplierRing S r)
local notation "Z" => ↥(multiplierZeroRing r S a)
local notation "π" => multiplierSpec (multiplierGround S r)
local notation "i" => multiplierSpec (multiplierZeroMap r S a)
local notation "g" => multiplierSpec (V := CommAlgCat.of L Ω) v
local notation "liftMod" T:arg => sheafCompose (Spec (CommRingCat.of T)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "Tₓ" => (orderTraceDiagram ι ψ L (multiplierLinearPhase r a b) ⋙ liftMod (A))
local notation "T𝓏" => (orderTraceDiagram ι ψ L (multiplierZeroMap r S a b) ⋙ liftMod (Z))

include B o j₀ odd nt in
/-- Additive and quadratic-sign Betti ranks of the multiplier phase
equal the corresponding closed-phase ranks after the geometric degree shift. -/
theorem projectMultiplierOrderRanks [Nontrivial S] [Nontrivial (A)] [Nontrivial (Z)]
    [IsNoetherian (Spec (.of (Z)))] [LocallyOfFiniteType (g)] (q : ℤ)
    (jx : CompactificationOf (Over.mk ((π) ≫ (g)))) (jz : CompactificationOf (Over.mk ((i) ≫ (g))))
    (u : S) (hu : IsUnit u) (et : Algebra.Etale S (KummerSign.Cover u)) :
    let N := (liftMod S).obj (KummerSign.signSheaf u et (O))
    multiplierCompactOrderRank ι ψ ((π) ≫ (g)) jx (q+2*r) (Tₓ) =
        multiplierCompactOrderRank ι ψ ((i) ≫ (g)) jz q (T𝓏) ∧
    multiplierCompactOrderRank ι ψ ((π) ≫ (g)) jx (q+2*r)
        ((Tₓ) ⋙ tensorRight ((etaleModuleInverseImage.{0,0} (O) (π)).obj N)) =
      multiplierCompactOrderRank ι ψ ((i) ≫ (g)) jz q
        ((T𝓏) ⋙ tensorRight ((etaleModuleInverseImage.{0,0} (O) (i)).obj N)) := by
  exact ⟨multiplierCompactOrderRank_congr ι ψ _ _ jx jz _ _ _ _
    (projectMultiplierAbsoluteTowerIso ι ψ L B o j₀ odd nt Ω S v r a b q jx jz),
    multiplierCompactOrderRank_congr ι ψ _ _ jx jz _ _ _ _
      (projectMultiplierAbsoluteTowerIso_sign ι ψ L B o j₀ odd nt Ω S v r a b q jx jz u hu et)⟩

end DimensionGrowth.BettiPhaseGraph
