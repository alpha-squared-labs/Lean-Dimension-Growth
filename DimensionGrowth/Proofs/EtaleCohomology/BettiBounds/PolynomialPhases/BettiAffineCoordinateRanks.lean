/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiPresentedCoordinates
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityChosenCompactComparison

/-! Compact ranks of the additive and signed integral diagrams on an
affine equation model, including the zero ring. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom EndpointOrthogonality ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier KummerSign
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k]
local notation "Λ" => Integral k
local notation "Ω" => Alg k
local notation "base" A:arg => ((algebraMap Ω A).comp (algebraMap k Ω)).toAlgebra

/-- Compact rank of an integral diagram after inverse limit and
specialization at the given character. -/
abbrev compactTowerRank {V X : Scheme.{0}} (j : V ⟶ X) [IsOpenImmersion j]
    (D : ℕᵒᵖ ⥤ ModSheaf V (Integral k)) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :=
  finrank Coeff ((ModuleCat.extendScalars (specialize k ι ψ)).obj
    (limit (D ⋙ fourierCompactModuleFunctor j (Λ) d)))

theorem compactTowerRank_congr {V X : Scheme.{0}} (j : V ⟶ X) [IsOpenImmersion j]
    {D T : ℕᵒᵖ ⥤ ModSheaf V (Integral k)} (e : D ≅ T) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    compactTowerRank j D ι ψ d = compactTowerRank j T ι ψ d :=
  ((ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso
    (Functor.isoWhiskerRight e (fourierCompactModuleFunctor j (Λ) d)))).toLinearEquiv.finrank_eq

theorem compactTowerRank_empty {V X : Scheme.{0}} [IsEmpty V] (j : V ⟶ X) [IsOpenImmersion j]
    (D : ℕᵒᵖ ⥤ ModSheaf V (Integral k)) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    compactTowerRank j D ι ψ d = 0 := by
  let H := fourierCompactModuleFunctor j (Λ) d
  have zero : IsZero (D ⋙ H) := (Functor.isZero_iff _).mpr fun a ↦ H.map_isZero
    (geometricStalks_conservative.isZero_iff.mpr (fun x ↦ isEmptyElim x) : IsZero (D.obj a))
  have z := (ModuleCat.extendScalars (specialize k ι ψ)).map_isZero ((limit.isLimit (D ⋙ H)).isZero_pt zero)
  change finrank Coeff ((ModuleCat.extendScalars (specialize k ι ψ)).obj (limit (D ⋙ H))) = 0
  let : Subsingleton ((ModuleCat.extendScalars (specialize k ι ψ)).obj (limit (D ⋙ H))) := ModuleCat.isZero_iff_subsingleton.mp z
  exact finrank_zero_of_subsingleton

/-- The induced compactification on the equation model is over the
geometric scalar field. -/
def affineStratumCompactification {B R : Type} [CommRing B] [CommRing R] [Algebra Ω B] [Algebra Ω R]
    (C : TauCeti.Compactification (Spec.algebraMap Ω B)) (s : Spec (.of R) ⟶ Spec (.of B))
    [IsImmersion s] [QuasiCompact (s ≫ C.j)]
    (base_eq : s ≫ Spec.algebraMap Ω B = Spec.algebraMap Ω R) : TauCeti.Compactification (Spec.algebraMap Ω R) :=
  TauCeti.Compactification.ofHom (s ≫ C.j).toImage ((s ≫ C.j).imageι ≫ C.p) (by
    rw [← Category.assoc,Scheme.Hom.toImage_imageι,Category.assoc,C.obj.ι_π,base_eq])

omit [Fintype k] in
theorem scalarMap_over {B R : Type} [CommRing B] [CommRing R] [Algebra Ω B] [Algebra Ω R]
    (φ : B →ₐ[Ω] R) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.algebraMap Ω B = Spec.algebraMap Ω R := by
  rw [Spec.algebraMap,Spec.algebraMap,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext φ.commutes))

variable {B R : Type} [CommRing B] [Nontrivial B] [Algebra (Alg k) B] [CommRing R] [Nontrivial R] [Algebra (Alg k) R]
    [IsNoetherian (Spec (.of R))] (φ : B →ₐ[Alg k] R)
local notation "pb" s:arg => arithmeticPullback s (ModuleCat.{0} (Λ))

/-- Pullback to the equation model keeps the successor maps of all the
regular Artin–Schreier levels. -/
@[no_expose] def additiveCoordinatesTower (s : Spec (.of R) ⟶ Spec (.of B))
    (fac : Spec.map (CommRingCat.ofHom φ.toRingHom) = s) (r : B) (r' : R) (eq : φ r = r') :
    letI := base B
    letI := base R
    fourierIntegralLevelDiagram (k := k) r ⋙ pb s ≅ fourierIntegralLevelDiagram (k := k) r' := by
  letI := base B
  letI := base R
  subst s
  exact phaseCoordinatePullback φ.toRingHom (fun x ↦ φ.commutes (algebraMap k Ω x)) r r' eq

/-- The signed tower has the same comparison for both marked
coordinates, on every nonempty model where the second is a unit. -/
@[no_expose] def signedCoordinatesTower (s : Spec (.of R) ⟶ Spec (.of B))
    (fac : Spec.map (CommRingCat.ofHom φ.toRingHom) = s) (r u : B) (r' u' : R)
    (hr : φ r = r') (hu : φ u = u') (et : Algebra.Etale B (Cover u)) (et' : Algebra.Etale R (Cover u')) :
    letI := base B
    letI := base R
    signedTower (k := k) r u et ⋙ pb s ≅ signedTower (k := k) r' u' et' := by
  letI := base B
  letI := base R
  subst s
  exact signedTower_baseChange φ.toRingHom (fun x ↦ φ.commutes (algebraMap k Ω x)) r u r' u' hr hu et et'

end DimensionGrowth.BettiPhaseGraph
