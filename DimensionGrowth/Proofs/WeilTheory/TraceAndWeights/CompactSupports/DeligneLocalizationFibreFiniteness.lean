/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneTorsionFibreLocalization
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiOpenPieceFiniteness
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiRegularCompactExcision

/-! A finite geometric cut of a finite lisse sheaf on the actual proper
fibre gives finiteness for all three arithmetic excision stalks. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Deligne
open EndpointOrthogonality EtaleBaseChange EtaleCompactSections EtaleLinearHom BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {X Y V : Scheme.{0}} (f : X ⟶ Y) [IsProper f] (O : X.Opens)
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Y) {R : Type} [CommRing R]
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (ℓ a : ℕ) [Fact ℓ.Prime] (ann : ℓ^a • 𝟙 F = 0)
  (j : V ⟶ pullback f s) [IsOpenImmersion j] [IsSeparated (j ≫ pullback.snd f s)]
  [LocallyOfFiniteType (j ≫ pullback.snd f s)] [QuasiCompact (j ≫ pullback.snd f s)]
  (L : ModSheaf V R ⥤ ModSheaf V R) [L.Additive] (cut : FourierFiniteCut L) (G : ModSheaf V R)
  (lc : G.IsLocallyConstantIn _ (fun E : ModuleCat.{0} R ↦ Finite E)) (annG : ℓ^a • 𝟙 G = 0)
local notation "M" => ModuleCat.{0} R
local notation "b" => pullback.fst f s
local notation "pb" => arithmeticPullback (b) (M)
local notation "P" => Scheme.pointSmallEtale s

include ann cut lc annG in
theorem properLocalizationStalks_finite (model : (pb).obj F ≅ (extensionByZero j R).obj (L.obj G)) (d : ℕ) :
    Finite ((P).sheafFiber.obj ((relativeDegree f R d).obj (openLocalization O.ι F).X₁) : M) ∧
    Finite ((P).sheafFiber.obj ((relativeDegree f R d).obj F) : M) ∧
    Finite ((P).sheafFiber.obj ((relativeDegree f R d).obj (openLocalization O.ι F).X₃) : M) := by
  have : IsProper (pullback.snd f s) := MorphismProperty.pullback_snd _ _ ‹IsProper f›
  let : IsSeparated (pullback.snd f s) := IsProper.toIsSeparated
  let : QuasiSeparated (pullback.snd f s) := IsSeparated.instQuasiSeparated _
  let : QuasiCompact j := QuasiCompact.of_comp j (pullback.snd f s)
  let C := TauCeti.Compactification.ofHom j (pullback.snd f s) rfl
  let U := (b) ⁻¹ᵁ O
  let E := (extensionByZero j R).obj (L.obj G)
  have pos := pow_pos (Fact.out : ℓ.Prime).pos a
  have whole : Finite (moduleCohomology E d) := compactFinite_of_finiteCut C L cut G lc ℓ a annG d
  have interior (q : ℕ) : Finite (moduleCohomology (openLocalization U.ι E).X₁ q) :=
    finiteCut_openCompact C L cut G lc ℓ a annG U q
  have closed := BettiPhaseGraph.boundary_finite U E d whole (interior (d+1))
  have : Finite (moduleCohomology (openLocalization U.ι E).X₁ d) := interior d
  let H := fourierModuleCohomologyFunctor (pullback f s) R d
  let o := (etaleModuleOpenRestriction U.ι R ⋙ extensionByZero U.ι R ⋙ H).mapIso model
  let z := (constructibleBoundaryFunctor (R:=R) U ⋙ H).mapIso model
  have : Finite ((etaleModuleOpenRestriction U.ι R ⋙ extensionByZero U.ι R ⋙ H).obj ((extensionByZero j R).obj (L.obj G))) := interior d
  have : Finite (H.obj ((extensionByZero j R).obj (L.obj G))) := whole
  have : Finite ((constructibleBoundaryFunctor (R:=R) U ⋙ H).obj ((extensionByZero j R).obj (L.obj G))) := closed
  refine ⟨Finite.of_injective _ ((properTorsionOpenStalkCohomology f O s F _ pos ann d).trans o.toLinearEquiv.toAddEquiv).injective,
    Finite.of_injective _ ((properTorsionStalkCohomology f s F _ pos ann d).trans (H.mapIso model).toLinearEquiv.toAddEquiv).injective,
    Finite.of_injective _ ((properTorsionClosedStalkCohomology f O s F _ pos ann d).trans z.toLinearEquiv.toAddEquiv).injective⟩

end DimensionGrowth.Deligne
