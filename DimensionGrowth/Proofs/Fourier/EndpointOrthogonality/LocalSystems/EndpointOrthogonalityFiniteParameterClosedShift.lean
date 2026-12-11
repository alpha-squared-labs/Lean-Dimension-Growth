/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFiniteParameterCompactImage
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointIncidence

/-! The finite coefficient of an incidence family on its original ambient
parameter chart, including the residual twist after integration. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X A B : Scheme.{0}} (p : X ⟶ A) (s : A ⟶ B) [IsFinite s] {Λ : Type} [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
local notation "SA" => Sheaf A.smallEtaleTopology M
local notation "SB" => Sheaf B.smallEtaleTopology M
local notation:max "pf" f:arg => EtaleBaseChange.push f Λ

/-- A finite map of parameters carries a known bounded derived shift to the
same shift of the actual finite direct image of its coefficient sheaf. -/
@[no_expose] def finiteParameterImage_single (F : Sheaf X.smallEtaleTopology M) (G : SA) (n : ℕ)
    (e : (relativeImage p Λ).obj F ≅ (DerivedCategory.Plus.singleFunctor SA n).obj G) :
    (relativeImage (p ≫ s) Λ).obj F ≅ (DerivedCategory.Plus.singleFunctor SB n).obj ((pf s).obj G) := by
  have := EtaleBaseChange.finite_push_exact s Λ
  let comp (d : ℕ) := (EtaleBaseChange.exactPostcomp (pf p) (pf s) (pf (p ≫ s))
    (thickeningPushComp Λ p s (p ≫ s) rfl) d).app F
  let H (d : ℕ) := DerivedCategory.Plus.homologyFunctor SA d
  let c (d : ℕ) := (Deligne.boundedRightDerivedIso (pf p) F d).symm ≪≫ (H d).mapIso e
  let top := c n ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso SA n).app G
  apply boundedRightDerived_single (pf (p ≫ s)) F n ((comp n).symm ≪≫ (pf s).mapIso top)
  intro d off
  let S := (DerivedCategory.Plus.singleFunctor SA n).obj G
  have zero : IsZero ((H d).obj S) := by
    by_cases lt : d < n
    · exact DerivedCategory.Plus.isZero_homology_of_isGE S n d (by exact_mod_cast lt)
    · exact DerivedCategory.Plus.isZero_homology_of_isLE S n d (by exact_mod_cast (lt_of_le_of_ne (Nat.le_of_not_gt lt) off.symm))
  exact ((pf s).map_isZero (zero.of_iso (c d))).of_iso (comp d).symm

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections ArtinSchreierTwist
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n t : ℕ} (E : Endpoint k n 1 t)
  (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "R" => chartRing (Z)
variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))]
  (A : Type) [CommRing A] [Algebra (Alg k) A] [FiniteDimensional (Alg k) A]
  (φ : chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)) →+* A)
local notation "g" => Spec.map (CommRingCat.ofHom φ)
local notation "u" => closedLineSingleCoordinate φ
local notation "W" => standardLineBaseCompactification (Alg k) A (standardLineProjectiveCompactification (Alg k))
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
local notation "F" Λ:arg ψ:arg => (arithmeticPullback (u) (ModuleCat.{0} Λ)).obj (E.freeChartCharacter h l (Z) Λ ψ)
local notation "G" Λ:arg ψ:arg => (arithmeticPullback (g) (ModuleCat.{0} Λ)).obj
  (characterSheaf (r) (finiteEtale_fibre k _ (r)).1 ψ)

/-- The closed phase after the finite test is integrated to the original
incidence chart. The residual character survives as its whole module sheaf. -/
@[no_expose] def incidenceFiniteParameter_compactShift [IsFinite (g)] [NeZero (2 : Alg k)]
    {Λ : Type} [Field Λ] [Finite Λ] [CharP Λ 2] (ψ : AddChar k Λ) :
    (relativeImage ((W).p ≫ (g)) Λ).obj ((extensionByZero (W).j Λ).obj (F Λ ψ)) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (Spec (.of (R))).smallEtaleTopology (ModuleCat.{0} Λ)) 2).obj
        ((EtaleBaseChange.push (g) Λ).obj (G Λ ψ)) :=
  finiteParameterImage_single (W).p (g) _ _ 2 (E.incidenceArtinLine_compactShift h l D A φ ψ)

/-- The same compact image on the ambient incidence chart at each invertible
cyclic coefficient precision, with the original residual character. -/
@[no_expose] def incidenceFiniteParameter_cyclicCompactShift [IsFinite (g)]
    (m : ℕ) (unit : (m : Alg k) ≠ 0) (ψ : AddChar k (ZMod m)) :
    (relativeImage ((W).p ≫ (g)) (ZMod m)).obj ((extensionByZero (W).j (ZMod m)).obj (F (ZMod m) ψ)) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (Spec (.of (R))).smallEtaleTopology (ModuleCat.{0} (ZMod m))) 2).obj
        ((EtaleBaseChange.push (g) (ZMod m)).obj (G (ZMod m) ψ)) :=
  finiteParameterImage_single (W).p (g) _ _ 2 (E.incidenceArtinLine_cyclicCompactShift h l D A φ m unit ψ)

end DimensionGrowth.Endpoint
