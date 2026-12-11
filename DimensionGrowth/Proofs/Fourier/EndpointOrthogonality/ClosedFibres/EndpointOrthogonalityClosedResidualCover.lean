/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitChartCompactLine
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCompactDegreeZero
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactParameterCover

/-! Étale descent of the compact higher images of a pulled-back residual
Artin–Schreier character. The single cover is the torsor of the residual
phase itself, over a possibly positive-dimensional parameter scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A Λ : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A] [Nontrivial A]
    [CommRing Λ] (r : A) (et : Algebra.Etale A (Cover k r)) (ψ : AddChar k Λ)
local notation "B" => Spec (.of A)
local notation "M" => ModuleCat.{0} Λ
local notation "P" => siteObject k r et
local notation "G" => characterSheaf r et ψ
local notation "C" Z:arg => (constantSheaf (Scheme.smallEtaleTopology Z) M).obj (ModuleCat.of Λ Λ)
local notation "pb" p:arg => arithmeticPullback p M

/-- The tautological root trivializes the residual character as a module
sheaf on the scheme of the finite étale cover. -/
@[no_expose] def residualCover_pullbackConstant : (pb (P).hom).obj (G) ≅ C (P).left := by
  let H := (constantSheaf (B).smallEtaleTopology M).obj (ModuleCat.of Λ Λ)
  let u := (coverTrivialization r et ψ).symm ≪≫ restrictConstant (P) (ModuleCat.of Λ Λ)
  exact (arithmeticPullbackOverIso M (P)).app (G) ≪≫ (sliceSheafEquiv M (P)).functor.mapIso u ≪≫
    ((arithmeticPullbackOverIso M (P)).app H).symm ≪≫ arithmeticPullbackConstant M (P).hom _

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of A)} (T : TauCeti.Compactification f)
local notation "H" d:arg => chartCompactHigherImage T Λ d
local notation "Gₓ" => (pb f).obj (G)
local notation "T'" => T.baseChange (P).hom
local notation "a" => pullback.fst f (P).hom
local notation "b" => pullback.snd f (P).hom
local notation "X'" => pullback f (P).hom

private def residualCover_interior : (pb (a)).obj (Gₓ) ≅ C (X') :=
  (arithmeticPullbackSquare M f (P).hom (a) (b) pullback.condition).app (G) ≪≫
    (pb (b)).mapIso (residualCover_pullbackConstant r et ψ) ≪≫ arithmeticPullbackConstant M (b) _

/-- In every degree, on the same finite cover of the parameters the actual
compact higher direct image is that of the constant rank-one sheaf. -/
@[no_expose] def residualCover_compactHigher (d : ℕ) :
    (pb (P).hom).obj ((H d).obj (Gₓ)) ≅ (chartCompactHigherImage (T') Λ d).obj (C (X')) :=
  compactHigherEtaleIso T (P).hom (Gₓ) d ≪≫
    (chartCompactHigherImage (T') Λ d).mapIso (residualCover_interior r et ψ)

/-- The twisted and constant compact higher images vanish in exactly the
same degrees on the original parameter scheme. -/
theorem residualCover_compactHigher_zero_iff (d : ℕ) :
    IsZero ((H d).obj (Gₓ)) ↔ IsZero ((H d).obj (C X)) := by
  let u (_ : Unit) := (P).hom
  have cover (x : B) : ∃ i, x ∈ Set.range (u i) := ⟨(),cover_surjective r et x⟩
  let e := (residualCover_interior (f := f) r et ψ) ≪≫ (arithmeticPullbackConstant M (a) _).symm
  exact (compactHigher_zero_iff_etaleCover T (Gₓ) u cover d).trans
    ((forall_congr' fun _ ↦ Iso.isZero_iff ((chartCompactHigherImage (T') Λ d).mapIso e)).trans
      (compactHigher_zero_iff_etaleCover T (C X) u cover d).symm)

/-- Even before identifying a higher direct image with fibre cohomology,
its actual geometric stalk is isomorphic to that of the constant compact
image. A choice of a root at the geometric point trivializes the line. -/
theorem residualCover_compactHigher_stalk (d : ℕ) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    Nonempty ((Scheme.pointSmallEtale s).sheafFiber.obj ((H d).obj (Gₓ)) ≅
      (Scheme.pointSmallEtale s).sheafFiber.obj ((H d).obj (C X))) := by
  obtain ⟨point,hb⟩ := cover_surjective r et (s default)
  obtain ⟨w,eq,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (P).hom s point hb
  let stalkIso := arithmeticPointStalkIso («A» := M) w (P).hom s eq
  let τ := residualCover_compactHigher r et ψ T d
  let σ := compactHigherEtaleIso T (P).hom (C X) d ≪≫
    (chartCompactHigherImage (T') Λ d).mapIso (arithmeticPullbackConstant M (pullback.fst f (P).hom) _)
  exact ⟨(stalkIso.app _).symm ≪≫ (Scheme.pointSmallEtale w).sheafFiber.mapIso (τ ≪≫ σ.symm) ≪≫ stalkIso.app _⟩

/-- For an arbitrary morphism to the parameter, the ordinary higher direct
images with its residual character and with constant coefficients become
isomorphic on the residual torsor. -/
@[no_expose] def residualCover_ordinaryHigher (d : ℕ) :
    (pb (P).hom).obj (((EtaleBaseChange.push f Λ).rightDerived d).obj (Gₓ)) ≅
      (pb (P).hom).obj (((EtaleBaseChange.push f Λ).rightDerived d).obj (C X)) := by
  let cmp := etaleParameterHigherIso (IsPullback.of_hasPullback f (P).hom).flip Λ d
  let e := residualCover_interior (f := f) r et ψ ≪≫ (arithmeticPullbackConstant M (a) _).symm
  exact cmp.app _ ≪≫ ((EtaleBaseChange.push (b) Λ).rightDerived d).mapIso e ≪≫ (cmp.app _).symm

/-- Concentration of the projective higher direct images may be checked
with constant coefficients on the original parameter scheme. -/
theorem residualCover_ordinaryHigher_zero_iff (d : ℕ) :
    IsZero (((EtaleBaseChange.push f Λ).rightDerived d).obj (Gₓ)) ↔
      IsZero (((EtaleBaseChange.push f Λ).rightDerived d).obj (C X)) := by
  let u (_ : Unit) := (P).hom
  have detect (V : Sheaf (B).smallEtaleTopology M) : IsZero V ↔ IsZero ((pb (P).hom).obj V) :=
    ⟨(pb (P).hom).map_isZero,fun h ↦ zero_of_etale_cover u V (fun x ↦ ⟨(),cover_surjective r et x⟩) (fun _ ↦ h)⟩
  exact (detect _).trans ((Iso.isZero_iff (residualCover_ordinaryHigher (f := f) r et ψ d)).trans (detect _).symm)

end DimensionGrowth.EndpointOrthogonality
