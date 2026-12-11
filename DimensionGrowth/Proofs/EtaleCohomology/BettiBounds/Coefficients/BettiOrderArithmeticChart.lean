/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderRepresentationSheaves
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderTowerArithmeticRank
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneAbsoluteCompactDeck
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactChartReduction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.AlgebraicClosureIndependence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTowerWeights

/-! Ranks of the actual weighted character tower on an affine geometric fibre,
computed over the original character field on the finite-field model. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance {R : Type} [CommRing R] : HasLimitsOfShape ℕᵒᵖ (ModuleCat.{1} R) :=
  (ModuleCat.hasLimitsOfSize.{0,0,1,0} (R:=R)).has_limits_of_shape ℕᵒᵖ

section Cartesian
variable {L Ω : Type} [Field L] [Fintype L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
  {X Y : Scheme.{0}} (f : X ⟶ Spec (.of L)) (j : CompactificationOf (Over.mk f))
  (p : Y ⟶ X) (g : Y ⟶ Spec (.of Ω)) [QuasiCompact g]
local notation "H" R:arg J:arg i:arg => DerivedCategory.Plus.singleFunctor _ (0:ℤ) ⋙
  compactlySupportedCohomologyGroup.{0,0} Ω g J R (i:ℤ)

/-- The same compactification of a Cartesian chart works for every coefficient
ring and nonnegative cohomological degree, naturally in the sheaf. -/
theorem cartesianChart_compactComparison (sq : IsPullback p g f (specAlgebraMap L Ω)) :
    ∃ J : CompactificationOf (Over.mk g), ∀ (R : Type) [CommRing R] (i : ℕ),
      Nonempty (compactSupportSheafCohomology R f j (AlgebraicClosure L) (i:ℤ) ≅
        etaleModuleInverseImage.{0,0} R p ⋙ H R J i) := by
  have : Surjective (𝟙 Y) := ⟨fun y ↦ ⟨y,rfl⟩⟩
  obtain ⟨J,all⟩ := Deligne.compactSheafIso_afterReduction f j p g sq (𝟙 _) g (Category.id_comp g)
  refine ⟨J,fun R _ i ↦ ?_⟩
  obtain ⟨comparison⟩ := all R (i:ℤ)
  rw [Category.id_comp] at comparison
  exact ⟨compactSupportSheafCohomologyAlgEquivIso R f j (IsAlgClosure.equiv L Ω (AlgebraicClosure L)) (i:ℤ) ≪≫
    comparison ≪≫ Functor.isoWhiskerLeft _ (Deligne.geometricCompactAbsoluteIso R g J i)⟩
end Cartesian

variable {k L A : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L]
  [CommRing A] [Nontrivial A] [Algebra L A] [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))]
  [IsNoetherianRing A] [ConnectedSpace (Spec (.of A))]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (P : A) (x : GeometricPoint (Spec (.of A)))
  (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A)))
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (2^(n+1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{1} (ZMod (2^(n+1))))]
  (j : CompactificationOf (Over.mk (Spec.algebraMap L A)))
local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "V" => B.obj (Spec (.of A)) hA
local instance orderArithmeticChartNoetherian : IsNoetherian (B.obj (Spec (.of A)) hA).obj := inferInstanceAs (IsNoetherian (Spec (.of A)))
local notation "F" => orderPhaseAdicSheaf (L:=L) ι ψ P x B hA
local notation "f" => Spec.algebraMap L A
local notation "tower" => LAdicSheaf.padicTower B (V) 2 (F)
local notation "χ" => (coefficientCharacter ι ψ).compAddMonoidHom (Algebra.trace k L).toAddMonoidHom

variable {Ω S : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [IsAlgClosure L Ω]
  [CommRing S] [Nontrivial S] [Algebra L S] [AlgebraicGeometry.IsNoetherian (Spec (.of S))]
  (φ : A →ₐ[L] S) (g : Spec (.of S) ⟶ Spec (.of Ω)) [QuasiCompact g]
local notation "π" => Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "up" => sheafCompose (Spec (.of S)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "T" => orderTraceDiagram ι ψ L (φ P) ⋙ (up)
local notation "dy" => etaleModuleRestrictScalars (algebraMap ℤ_[2] (O)) (Spec (.of S))
local notation "rat" => ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[2] ℚ_[2])

omit [Algebra k L] [Nontrivial A] [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))]
    [ConnectedSpace (Spec (.of A))] [Nontrivial S] [AlgebraicGeometry.IsNoetherian (Spec (.of S))] in
/-- An integral tower model on the geometric chart gives the original compact
rank in every degree from its arithmetic rational rank and the coefficient degree. -/
theorem orderRank_onCartesianChart (sq : IsPullback (π) g (f) (specAlgebraMap L Ω))
    (F₀ : LAdicSheaf.{0,1} B (V) 2) (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) (Spec (.of S)))
    (model : LAdicSheaf.padicTower B (V) 2 F₀ ⋙ etaleModuleInverseImage.{0,0} ℤ_[2] (π) ≅
      Deligne.positivePrecision ⋙ D ⋙ (dy)) (r : ℕ → ℕ)
    (hR : ∀ i : ℕ, Module.finrank ℚ_[2] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      B (V) 2 (f) j (AlgebraicClosure L) F₀ (i:ℤ)) = Module.finrank ℚ_[2] (Kχ) * r i) :
    ∃ J : CompactificationOf (Over.mk g), ∀ i : ℕ, multiplierCompactOrderRank ι ψ g J (i:ℤ) D = r i := by
  obtain ⟨J,all⟩ := cartesianChart_compactComparison (f) j (π) g sq
  refine ⟨J,fun i ↦ ?_⟩
  let H := DerivedCategory.Plus.singleFunctor _ (0:ℤ) ⋙ compactlySupportedCohomologyGroup.{0,0} Ω g J ℤ_[2] (i:ℤ)
  obtain ⟨E⟩ := all ℤ_[2] i
  let sys := (LAdicSheaf.padicTowerCohomologyIso B (V) 2 (f) j (AlgebraicClosure L) F₀ (i:ℤ)).symm ≪≫
    Functor.isoWhiskerLeft (LAdicSheaf.padicTower B (V) 2 F₀) E ≪≫ Functor.isoWhiskerRight
      model H
  let iso := (rat).mapIso (HasLimit.isoOfNatIso sys ≪≫ Functor.Initial.limitIso Deligne.positivePrecision (D ⋙ (dy) ⋙ H))
  let K := characterCoefficientField ι ψ
  apply Nat.eq_of_mul_eq_mul_left (show 0 < Module.finrank ℚ_[2] K from Module.finrank_pos)
  exact (multiplierCompactOrderRank_dyadic g J i ι ψ D).symm.trans
    (iso.symm.toLinearEquiv.finrank_eq.trans (hR i))

/-- A single compactification compares the original geometric ranks and the
arithmetic cohomology in every nonnegative degree. -/
theorem orderPhase_geometricRank_onChart (sq : IsPullback (π) g (f) (specAlgebraMap L Ω))
    (odd : ringChar k ≠ 2) :
    ∃ J : CompactificationOf (Over.mk g), ∀ i : ℕ,
      multiplierCompactOrderRank ι ψ g J (i:ℤ) (T) =
        restrictedPhase_coefficientRank 2 P (χ) x B hA j (i:ℤ) := by
  exact orderRank_onCartesianChart (k:=k) (L:=L) (adj:=adj) (shV:=shV) (shT:=shT) ι ψ B hA j φ g sq (F) (T)
    (orderPhaseAdic_geometricTowerIso (L:=L) ι ψ P x B hA φ (φ P) rfl odd) _
    (fun i ↦ orderPhaseAdicSheaf_finrank (L:=L) ι ψ P x B hA j (i:ℤ))

end DimensionGrowth.BettiPhaseGraph
