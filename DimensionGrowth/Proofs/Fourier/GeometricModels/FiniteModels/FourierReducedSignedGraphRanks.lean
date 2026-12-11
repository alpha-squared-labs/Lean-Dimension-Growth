/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactNilpotentInvariance
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedGraphCartesian

/-! A reduced Fourier phase graph computes the compact rank of its original
scheme-theoretic section, including a nonreduced fibre. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EtaleCompactSections BettiPhaseGraph EllipticArtinSchreier KummerSign ArtinSchreierTwist.FiniteCoefficients ConstructiblePhaseModel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : A) (et : Algebra.Etale A (Cover u))
    {W V Y : Scheme.{0}} [CompactSpace V] [QuasiSeparatedSpace V] [CompactSpace W] [QuasiSeparatedSpace W]
    (π : Spec (.of A) ⟶ Y) (j : CompactificationOf (Over.mk π)) (g : W ⟶ Y)
    {t : V ⟶ Spec (.of A)} {q : V ⟶ W} [IsSeparated q] [LocallyOfFiniteType q] (sq : IsPullback t q π g)
    {n : ℕ} {S : Set (Vec (Alg k) n)} {h f : Vec (Alg k) n → Alg k}
    (M : ConstructiblePhaseModel (k:=k) S f) (U : ConstructiblePhaseModel (k:=k) S h)
    (nz : ∀ x ∈ S,h x ≠ 0) (odd : ringChar k≠2) (openLocus : IsOpen M.locus)
local notation "Ω" => Alg k
local notation "B" => U.unitChart
local notation "loc" => algebraMap (fourierComponentRing S) (B)
local notation "e" => interiorToUnitInteriorIso M U nz
local notation "t₁" => (e).hom ≫ U.unitChartInterior.ι
local notation "raw" => signedTower (k:=k) r u et
local notation "Λ" => Integral k

include openLocus sq in
/-- The upper scheme in the pullback square is allowed to carry
nilpotents. A finite universal homeomorphism from the phase interior
suffices to compare its genuine signed compact Betti group. -/
theorem signedSectionRank_eq_reducedGraphModule (a : A →+* (B))
    (base : ∀ c,a (algebraMap k A c)=algebraMap Ω (B) (algebraMap k Ω c))
    (hr : a r=loc M.phase) (hu : a u=loc U.phase)
    (w : W ⟶ Spec (.of Ω)) [IsSeparated w] [LocallyOfFiniteType w] (J : CompactificationOf (Over.mk w))
    (d : M.interiorOpen.toScheme ⟶ V) [IsFinite d] [UniversalHomeomorphism d]
    (coords : d ≫ t = (t₁) ≫ Spec.map (CommRingCat.ofHom a))
    (geom : (e).hom ≫ U.unitChartInterior.ι ≫ Spec.algebraMap Ω (B) = d ≫ q ≫ w) (i : ℕ) :
    signedDirectImageSectionRank ι ψ r u et π j g w J i = Module.finrank Coeff (M.signCompactModule U nz odd ι ψ i) := by
  let := U.unitChart_nontrivial nz
  let := ((algebraMap Ω (B)).comp (algebraMap k Ω)).toAlgebra
  let : Algebra.FiniteType Ω (B) := Algebra.FiniteType.trans (S:=fourierComponentRing S) inferInstance inferInstance
  have : LocallyOfFiniteType (Spec.algebraMap Ω (B)) := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  let : IsNoetherian (Spec (.of (B))) := { __ := LocallyOfFiniteType.isLocallyNoetherian (Spec.algebraMap Ω (B)) }
  let C₀ := U.unitCompactification odd
  let C := TauCeti.Compactification.ofHom (U.unitChartInterior.ι ≫ C₀.j) C₀.p (by rw [Category.assoc,C₀.obj.ι_π])
  let Cr := C.precomp (e).hom geom
  let et' := U.unitChartEtale odd nz
  let a₀ := Spec.map (CommRingCat.ofHom a)
  let D := signedTower (k:=k) (loc M.phase) (loc U.phase) et'
  let F := arithmeticPullback (t₁) (ModuleCat.{0} (Λ))
  let cmp := signedTower_baseChange (k:=k) a base r u (loc M.phase) (loc U.phase) hr hu et et'
  let tower : (raw) ⋙ arithmeticPullback (d ≫ t) (ModuleCat.{0} (Λ)) ≅ D ⋙ F := by
    rw [coords]
    exact Functor.isoWhiskerLeft (raw) (arithmeticPullbackComp (ModuleCat.{0} (Λ)) (t₁) a₀) ≪≫ Functor.isoWhiskerRight cmp F
  exact (signedSectionRank_onFiniteHomeomorphism d ι ψ r u et π j g w J sq Cr odd i).trans
    ((compactTowerRank_congr Cr.j tower ι ψ i).trans (M.locallyClosedSignedCompactIso U nz odd openLocus C ι ψ i).toLinearEquiv.finrank_eq.symm)

end DimensionGrowth.Fourier
