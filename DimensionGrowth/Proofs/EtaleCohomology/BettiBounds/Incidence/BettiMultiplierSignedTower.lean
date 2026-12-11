/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierAbsoluteTower
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LocallyFreeProjectionFormula

/-! The geometric multiplier shift for the whole integral diagram, with
a locally free coefficient or the actual quadratic sign on a unit chart. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EndpointOrthogonality
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 200000
local notation "Mod" R:arg X:arg => EtaleModules.{0,0} R X
local notation "single" d:arg => DerivedCategory.Plus.singleFunctor _ d
local notation "shr" R:arg f:arg j:arg => derivedLowerShriek.{0,0} f j R

open MonoidalCategory
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
local notation "tensor" N:arg => MonoidalCategory.tensorRight N

/-- Pulling a locally free coefficient from the parameter through the
relative compact comparison respects all input morphisms. -/
@[no_expose] def multiplierRelativeTowerTensor {J : Type*} [Category* J] (R : Type) [CommRing R]
    {X Z S : Scheme.{0}} (p : X ⟶ S) (jp : CompactificationOf (Over.mk p)) (i : Z ⟶ S)
    (T : J ⥤ Mod R X) (V : J ⥤ Mod R Z) (d : ℤ) (N : Mod R S) (free : IsLocallyFreeEtaleModule R N)
    (rel : T ⋙ single (0:ℤ) ⋙ shr R p jp ≅ (V ⋙ etaleModuleDirectImage.{0,0} R i) ⋙ single d) :
    (T ⋙ tensor ((etaleModuleInverseImage.{0,0} R p).obj N)) ⋙ single (0:ℤ) ⋙ shr R p jp ≅
      ((V ⋙ tensor ((etaleModuleInverseImage.{0,0} R i).obj N)) ⋙ etaleModuleDirectImage.{0,0} R i) ⋙ single d := by
  let F := tensor ((etaleModuleInverseImage.{0,0} R p).obj N)
  let G := tensor N
  let I := etaleModuleDirectImage.{0,0} R i
  have hf := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_inverseImage p N free
  have hg := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_isLocallyConstantWith N free
  have := hf.1
  have := hf.2.1
  have := hf.2.2
  have := hg.1
  have := hg.2.1
  have := hg.2.2
  let first := Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft T (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle F 0).symm) (shr R p jp)
  let proj := Functor.isoWhiskerLeft (T ⋙ single (0:ℤ)) (derivedLowerShriekProjectionIso p jp N free)
  let move := Functor.isoWhiskerRight rel G.mapDerivedCategoryPlus
  let back := Functor.isoWhiskerLeft (V ⋙ I) (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle G d)
  let last := Functor.isoWhiskerRight (Functor.isoWhiskerLeft V (etaleModuleDirectImageProjectionIso i N free).symm) (single d)
  exact first ≪≫ proj ≪≫ move ≪≫ back ≪≫ last

open EllipticArtinSchreier Stacks.ArtinSchreier
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin L)).obj (cover L (Polynomial L) Polynomial.X))
    (j₀ : CompactificationOf (Over.mk (affineLineStructureMap L))) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (S : CommAlgCat.{0} L) (v : Ω →ₐ[L] S)
    (r : ℕ) (a : Fin r → S) (b : S)
local notation "O" => ↥(characterOrder ι ψ)
local notation "A" => ↥(multiplierRing S r)
local notation "Z" => ↥(multiplierZeroRing r S a)
local notation "π" => multiplierSpec (multiplierGround S r)
local notation "i" => multiplierSpec (multiplierZeroMap r S a)
local notation "g" => multiplierSpec (V := CommAlgCat.of L Ω) v
local notation "liftMod" T:arg => sheafCompose (Spec (CommRingCat.of T)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "D" t:arg T:arg => (orderTraceDiagram ι ψ L t ⋙ liftMod T)

include B o j₀ odd nt in
/-- The full degree-shift diagram with a locally free coefficient pulled
from the parameter scheme. -/
@[no_expose] def projectMultiplierAbsoluteTowerIso_locallyFree [Nontrivial (A)] [Nontrivial (Z)]
    [IsNoetherian (Spec (.of (Z)))] [LocallyOfFiniteType (g)] (q : ℤ)
    (jx : CompactificationOf (Over.mk ((π) ≫ (g)))) (jz : CompactificationOf (Over.mk ((i) ≫ (g))))
    (N : Mod (O) (Spec (.of S))) (free : IsLocallyFreeEtaleModule (O) N) :
    (D (multiplierLinearPhase r a b) (A) ⋙ tensor ((etaleModuleInverseImage.{0,0} (O) (π)).obj N)) ⋙
      multiplierCompactDegree (O) ((π) ≫ (g)) jx (q+2*r) ≅
      (D (multiplierZeroMap r S a b) (Z) ⋙ tensor ((etaleModuleInverseImage.{0,0} (O) (i)).obj N)) ⋙
        multiplierCompactDegree (O) ((i) ≫ (g)) jz q := by
  have : IsClosedImmersion (i) := IsClosedImmersion.spec_of_surjective _ (multiplierZeroMap_surjective r S a)
  have : LocallyOfFiniteType (π) := multiplierGroundSpec_finiteType r S
  have : QuasiCompact (π) := quasiCompact_of_compactSpace _
  have : QuasiCompact (g) := quasiCompact_of_compactSpace _
  let jp : CompactificationOf (Over.mk (π)) := Nonempty.some IsCofiltered.nonempty
  let jg : CompactificationOf (Over.mk (g)) := Nonempty.some IsCofiltered.nonempty
  let rel := projectMultiplierRelativeDerivedTowerIso ι ψ L B o j₀ odd nt Ω S v r a b jp
  let tw := multiplierRelativeTowerTensor (O) (π) jp (i) _ _ _ N free rel
  have tors {W : Type} [CommRing W] [Nontrivial W] [Algebra L W] (x : W)
      (f : Spec (.of W) ⟶ Spec (.of S)) (d : ℤ) (n : ℕᵒᵖ) :
      isTorsionPlus.{0,0} (O) (Spec (.of W)) ((single d).obj (((D x W) ⋙
        tensor ((etaleModuleInverseImage.{0,0} (O) f).obj N)).obj n)) := by
    let U := liftMod W
    have : U.Additive := ⟨by intros; rfl⟩
    have : PreservesFiniteColimits U := liftModuleFiniteColimits (O) _
    have h := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_inverseImage f N free
    have := h.1
    have := h.2.2
    exact torsionSingle_of_scalarReduction (scalarQuotient_map (scalarQuotient_map
      (orderPhaseDiagram_scalarQuotient ι ψ L odd x n.unop) U) (tensor ((etaleModuleInverseImage.{0,0} (O) f).obj N))) (pow_pos (by decide) _) d
  have deg : (2 : ℤ) * (r : ℤ) = ((2*r : ℕ) : ℤ) := by omega
  rw [deg]
  exact multiplierAbsoluteTowerOfClosed (O) (π) (i) (g) jp jg jx jz _ _ _ q
    (tors _ (π) 0) (tors _ (i) _) tw

include B o j₀ odd nt in
/-- The actual quadratic sign of an invertible function on the geometric
parameter can be used over the integral character order, even above two. -/
@[no_expose] def projectMultiplierAbsoluteTowerIso_sign [Nontrivial S] [Nontrivial (A)] [Nontrivial (Z)]
    [IsNoetherian (Spec (.of (Z)))] [LocallyOfFiniteType (g)] (q : ℤ)
    (jx : CompactificationOf (Over.mk ((π) ≫ (g)))) (jz : CompactificationOf (Over.mk ((i) ≫ (g))))
    (u : S) (hu : IsUnit u) (et : Algebra.Etale S (KummerSign.Cover u)) :
    let N := (liftMod S).obj (KummerSign.signSheaf u et (O))
    (D (multiplierLinearPhase r a b) (A) ⋙ tensor ((etaleModuleInverseImage.{0,0} (O) (π)).obj N)) ⋙
      multiplierCompactDegree (O) ((π) ≫ (g)) jx (q+2*r) ≅
      (D (multiplierZeroMap r S a b) (Z) ⋙ tensor ((etaleModuleInverseImage.{0,0} (O) (i)).obj N)) ⋙
        multiplierCompactDegree (O) ((i) ≫ (g)) jz q := by
  let : Algebra Ω S := v.toRingHom.toAlgebra
  have twoK := isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)
  have two : IsUnit (2 : Ω) := by simpa only [map_ofNat] using (twoK.map (algebraMap k L)).map (algebraMap L Ω)
  exact projectMultiplierAbsoluteTowerIso_locallyFree ι ψ L B o j₀ odd nt Ω S v r a b q jx jz _
    (liftedKummerSign_locallyFree (O) Ω two u hu et)

end DimensionGrowth.BettiPhaseGraph
