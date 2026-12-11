/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierOrientation

/-! Compact integration over the geometric field for a coefficient varying
on the original affine parameter scheme. In particular the coefficient need
only be locally free on the chosen parameter space (for example a unit
chart), independently of the number of equations. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Polynomial
open Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

private theorem cohomologyFromFiniteSupport (R : Type) [CommRing R] [Finite R] {X Z S Y : Scheme.{0}}
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace S] [QuasiSeparatedSpace S]
    [CompactSpace Y] [QuasiSeparatedSpace Y] (π : X ⟶ S) [IsSeparated π] [LocallyOfFiniteType π]
    (i : Z ⟶ S) [IsFinite i] (g : S ⟶ Y) [IsSeparated g] [LocallyOfFiniteType g]
    (jπ : CompactificationOf (Over.mk π)) (jg : CompactificationOf (Over.mk g))
    (jx : CompactificationOf (Over.mk (π ≫ g))) (jz : CompactificationOf (Over.mk (i ≫ g)))
    (F : EtaleModules.{0,0} R X) (N : EtaleModules.{0,0} R Z) (d q : ℤ)
    (e : (derivedLowerShriek.{0,0} π jπ R).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F) ≅
      (DerivedCategory.Plus.singleFunctor _ d).obj ((etaleModuleDirectImage.{0,0} R i).obj N)) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor _ (q+d)).obj ((derivedLowerShriek.{0,0} (π ≫ g) jx R).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≅
      (DerivedCategory.Plus.homologyFunctor _ q).obj ((derivedLowerShriek.{0,0} (i ≫ g) jz R).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj N))) := by
  have : QuasiCompact g := quasiCompact_of_compactSpace _
  let first := (derivedLowerShriekCompIso R π g jπ jg jx).app
    ⟨(DerivedCategory.Plus.singleFunctor _ 0).obj F, isTorsionPlus_of_finite R _ _⟩
  let last := (derivedLowerShriekCompDirectImageIsoOfIsFinite R i g jg jz).app
    ⟨(DerivedCategory.Plus.singleFunctor _ d).obj N, isTorsionPlus_of_finite R _ _⟩
  let e' := e ≪≫ (Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso (etaleModuleDirectImage.{0,0} R i) d).app N
  exact ⟨(DerivedCategory.Plus.homologyFunctor _ (q+d)).mapIso
    (first ≪≫ (derivedLowerShriek.{0,0} g jg R).mapIso e' ≪≫ last.symm) ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso (derivedLowerShriek.{0,0} (i ≫ g) jz R) q d).app N⟩

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] (n : ℕ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin L)).obj (cover L (Polynomial L) Polynomial.X))
    (j₀ : CompactificationOf (Over.mk (affineLineStructureMap L)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "Rₙ" => characterOrderLevel ι ψ n
local notation "ASₙ" => affineLineArtinSchreierSheaf L (Rₙ) (orderTraceCharacterLevel ι ψ L n) B o
local notation "Mod" A:arg => EtaleModules.{0,0} (Rₙ) (Spec (.of A))
local notation "pb" f:arg => etaleModuleInverseImage.{0,0} (Rₙ) f
local notation "H" j:arg => DerivedCategory.Plus.homologyFunctor _ j
local notation "weight" p:arg G:arg b:arg => (pb p).obj G ⊗ (pb (multiplierConstantMap (F := L) b)).obj (ASₙ)
local notation "compact" p:arg j:arg M:arg => (derivedLowerShriek.{0,0} p j (Rₙ)).obj
  ((DerivedCategory.Plus.singleFunctor _ 0).obj M)

include j₀ odd nt in
/-- For a finite-type affine scheme over an algebraically closed extension
and any finite locally free coefficient on that scheme, geometric compact
cohomology in degree `q+2r` of the full multiplier phase equals degree `q`
on the common zero locus with the original coefficient and residual phase. -/
theorem multiplierSystem_geometricBaseCoefficient (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra L Ω]
    (S : CommAlgCat.{0} L) (v : Ω →ₐ[L] S)
    [ft : LocallyOfFiniteType (multiplierSpec (V := CommAlgCat.of L Ω) v)] (r : ℕ) (a : Fin r → S)
    (b : S) (G : Mod S) (hG : IsLocallyFreeEtaleModule (Rₙ) G) (q : ℤ)
    (jx : CompactificationOf (Over.mk (multiplierSpec (multiplierGround S r) ≫ multiplierSpec (V := .of L Ω) v)))
    (jz : CompactificationOf (Over.mk (multiplierSpec (multiplierZeroMap r S a) ≫ multiplierSpec (V := .of L Ω) v))) :
    let g := multiplierSpec (V := .of L Ω) v
    let π := multiplierSpec (multiplierGround S r)
    let i := multiplierSpec (multiplierZeroMap r S a)
    Nonempty ((H (q + 2*r)).obj (compact (π ≫ g) jx (weight π G (multiplierLinearPhase r a b))) ≅
      (H q).obj (compact (i ≫ g) jz (weight i G (multiplierZeroMap r S a b)))) := by
  let g := multiplierSpec (V := .of L Ω) v
  let π := multiplierSpec (multiplierGround S r)
  let i := multiplierSpec (multiplierZeroMap r S a)
  have : LocallyOfFiniteType π := multiplierGroundSpec_finiteType r S
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ (multiplierZeroMap_surjective r S a)
  have : QuasiCompact π := quasiCompact_of_compactSpace _
  have : QuasiCompact g := quasiCompact_of_compactSpace _
  let jπ : CompactificationOf (Over.mk π) := Nonempty.some IsCofiltered.nonempty
  let jg : CompactificationOf (Over.mk g) := Nonempty.some IsCofiltered.nonempty
  let T := multiplierTopFactor ι ψ L n j₀
  have eq : Spec.algebraMap L S = g ≫ Spec.algebraMap L Ω := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun x ↦ (v.commutes x).symm)
  let s := multiplierTop_orientedUnit ι ψ L Ω j₀ odd n
  let t : (pb (Spec.algebraMap L S)).obj T ≅ 𝟙_ (Mod S) :=
    eqToIso (congrArg (fun f ↦ (pb f).obj T) eq) ≪≫ (etaleModuleInverseImageCompIso (Rₙ) g _).app T ≪≫
      (pb g).mapIso s ≪≫ (Functor.Monoidal.εIso (pb g)).symm
  obtain ⟨e⟩ := multiplierSystem_fromClosed ι ψ L n B o j₀ odd nt S r a b G hG jπ
  let c := (pb i).mapIso (multiplierTopTwistIso t r G) ⊗ᵢ Iso.refl ((pb
    (multiplierConstantMap (F := L) (multiplierZeroMap r S a b))).obj (ASₙ))
  let e' := e ≪≫ (DerivedCategory.Plus.singleFunctor _ (2*(r:ℤ))).mapIso
    ((etaleModuleDirectImage.{0,0} (Rₙ) i).mapIso c)
  exact cohomologyFromFiniteSupport (Rₙ) π i g jπ jg jx jz _ _ (2*r) q e'

end DimensionGrowth.BettiPhaseGraph
