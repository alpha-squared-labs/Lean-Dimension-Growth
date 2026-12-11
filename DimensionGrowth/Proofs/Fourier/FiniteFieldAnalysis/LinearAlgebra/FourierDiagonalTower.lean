/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedFreeSpaceSheafTower
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityAbsoluteFreeSpaceShift

/-! On the Fourier antidiagonal the two linear phases cancel. Integration
of a phase pulled back from the base gives its original integral diagram
in degree twice the relative dimension. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.Fourier
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom EtaleBaseChange ArtinSchreierTwist
  ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    {A : Type} [CommRing A] [Nontrivial A] [Algebra K A] [Algebra k A]
    [LocallyOfFiniteType (Spec.algebraMap K A)] (m : ℕ) (r : A)
local notation "π" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* Poly A m))
local notation "V" => freeSpaceLineModel K A m
local notation "S" => Spec (.of A)
local notation "t" => (MvPolynomial.C r : Poly A m)
local notation "Λ" => Integral k
local notation "T" => fourierIntegralLevelDiagram (k := k) (t)
local notation "U" => fourierIntegralLevelDiagram (k := k) r
local notation "J" a:arg => (T) ⋙ chartCompactHigherImage (V) (Λ) a
local notation "L" a:arg => Level k a
local notation "F" a:arg => levelSheaf (t) (finiteEtale_fibre k _ (t)).1 a
local notation "G" a:arg => levelSheaf r (finiteEtale_fibre k _ r).1 a

private def diagonalShift (a : ℕ) :
    (chartCompactImage (V) (L a)).obj (F a) ≅
      (DerivedCategory.Plus.singleFunctor (ModSheaf (S) (L a)) (2*m : ℕ)).obj (G a) := by
  have := finite_level k a
  let χ := universal k (ZMod (2^a))
  let e := characterPullback χ (MvPolynomial.C : A →+* Poly A m) (fun _ ↦ rfl) r (t) rfl
  exact (chartCompactImage (V) (L a)).mapIso e.symm ≪≫
    freeSpaceLineCompactShift K A a (G a) (characterSheaf_isLocallyLine r (finiteEtale_fibre k _ r).1 χ) m

/-- In the integration variables a constant phase has only degree 2m,
already as a diagram over the integral group ring. -/
theorem diagonalIntegral_off (d : ℕ) (off : d ≠ 2*m) : IsZero (J d) := by
  apply (Functor.isZero_iff _).mpr
  intro b
  let a := b.unop
  let H := DerivedCategory.Plus.homologyFunctor (ModSheaf (S) (L a)) d
  let e := (Deligne.boundedRightDerivedIso (push (V).p (L a)) _ d).symm ≪≫ H.mapIso (diagonalShift (k := k) K m r a)
  let X := (DerivedCategory.Plus.singleFunctor (ModSheaf (S) (L a)) (2*m : ℕ)).obj (G a)
  have zero : IsZero (H.obj X) := by
    by_cases low : d < 2*m
    · exact DerivedCategory.Plus.isZero_homology_of_isGE X (2*m : ℕ) d (by omega)
    · exact DerivedCategory.Plus.isZero_homology_of_isLE X (2*m : ℕ) d (by omega)
  exact ((restrictCoeff (S) (modPow k a)).map_isZero (zero.of_iso e)).of_iso
    ((compactHigherRestrictCoefficients (modPow k a) (V) d).app (F a)).symm

/-- In degree 2m all the original successor morphisms are compatible with
the residual phase over the base. -/
def diagonalIntegral_top : (J (2*m)) ≅ (U) := by
  have : IsNoetherian (S) := { __ := LocallyOfFiniteType.isLocallyNoetherian (Spec.algebraMap K A) }
  apply regularResidualSheafTowerIso r
  · intro a
    obtain ⟨i,w,short⟩ := affineLevelDiagram_successor_shortExact (k := k) (t) a
    let Z := ShortComplex.mk i ((T).map (homOfLE a.le_succ).op) w
    have ex := Deligne.smallExtensionByZero_shortExact (V).j (Λ) Z short
    obtain ⟨δ,_,seq⟩ := Stacks.Cohomology.RightDerivedDelta.exists_delta_exact_composableArrows₅ ex (push (V).p (Λ))
    have zero := (Functor.isZero_iff _).mp (diagonalIntegral_off (k := k) K m r (2*m+1) (by omega)) (op 1)
    exact ((seq (2*m)).exact 1).epi_f (zero.eq_of_tgt _ _)
  · intro a
    let H := DerivedCategory.Plus.homologyFunctor (ModSheaf (S) (L a)) (2*m : ℕ)
    let e := (Deligne.boundedRightDerivedIso (push (V).p (L a)) _ (2*m)).symm ≪≫
      H.mapIso (diagonalShift (k := k) K m r a) ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (2*m : ℕ)).app (G a)
    exact ⟨((compactHigherRestrictCoefficients (modPow k a) (V) (2*m)).app (F a)).symm ≪≫
      (restrictCoeff (S) (modPow k a)).mapIso e⟩

/-- Absolute integration over affine m-space shifts the actual compact tower
of the remaining phase by 2m on one compactification in every degree. -/
theorem diagonalIntegral_absolute (C : TauCeti.Compactification (Spec.algebraMap K A)) :
    ∃ M : TauCeti.Compactification ((π) ≫ Spec.algebraMap K A),
      (∀ d < 2*m, IsZero ((T) ⋙ fourierCompactModuleFunctor M.j (Λ) d)) ∧
      ∀ d, Nonempty ((T) ⋙ fourierCompactModuleFunctor M.j (Λ) (2*m+d) ≅
        (U) ⋙ fourierCompactModuleFunctor C.j (Λ) d) := by
  obtain ⟨M,_,low,top⟩ := absoluteFreeSpaceShift C m (T) (U) (2*m)
    (fun a ↦ ⟨2^a.unop,pow_pos (by decide) _,fourierIntegralLevelDiagram_annihilator (k := k) (t) a.unop⟩)
    (diagonalIntegral_top (k := k) K m r) (diagonalIntegral_off (k := k) K m r)
  exact ⟨M,low,top⟩

local notation "Φ" x:arg => (Scheme.pointSmallEtale (geometricPoint x)).sheafFiber (A := ModuleCat.{0} (Λ))

/-- After taking the integral limit, every geometric stalk of the antidiagonal
term specializes to one coefficient line in degree 2m. -/
def diagonalStalk_topLine (x : (S)) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit ((J (2*m)) ⋙ (Φ x))) ≅
      ModuleCat.of Coeff Coeff := by
  let D := (U) ⋙ (Φ x)
  let line : ModuleCat.of (Λ) (Λ) ≅ limit D := regularTowerLimit k D (fun a ↦ by
    have := phaseLevel_successor_epi (k := k) r a
    exact inferInstanceAs (Epi ((Φ x).map ((U).map (homOfLE a.le_succ).op)))) (fun a ↦
    ⟨(regularResidualStalk (k := k) r x a).symm⟩)
  let e := HasLimit.isoOfNatIso (Functor.isoWhiskerRight (diagonalIntegral_top (k := k) K m r) (Φ x))
  exact (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (e ≪≫ line.symm) ≪≫
    FixedSquareEllipticOpen.extendRegularIso (specialize k ι ψ)

/-- All other geometric compact-image stalks vanish after the same limit and
specialization. -/
theorem diagonalStalk_off (x : (S)) (d : ℕ) (off : d ≠ 2*m) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit ((J d) ⋙ (Φ x)))) := by
  apply Functor.map_isZero
  apply isZero_limit_of_forall_isZero
  exact fun a ↦ (Φ x).map_isZero ((Functor.isZero_iff _).mp (diagonalIntegral_off (k := k) K m r d off) a)

end DimensionGrowth.Fourier
