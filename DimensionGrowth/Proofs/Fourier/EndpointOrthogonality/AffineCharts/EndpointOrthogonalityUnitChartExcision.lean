/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenCharacterExcision
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitChosenCompactification

/-! Absolute integral unit-chart cohomology is fixed by every deck scalar
before specialization. It can therefore be removed from the entire compact
tower by the actual localization map, rather than by comparing dimensions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom EtaleBaseChange ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k K A : Type} [Field k] [Fintype k] [Field K] [IsSepClosed K] [CommRing A] [Nontrivial A] [Algebra k A]
    (r : A) {g : Spec (.of A) ⟶ Spec (.of K)} (C : TauCeti.Compactification g)
local notation "Λ" => Integral k
local notation "T" => fourierIntegralLevelDiagram (k := k) r

/-- The fixed action descends to each actual absolute group over the common
integral ring. The statement applies even when the open group is nonzero. -/
theorem regularPhase_absoluteFixedAtLevel (fixed : RegularPhaseFixed (k := k) r C) (a d : ℕ) (z : k) :
    universal k ℤ_[2] z • 𝟙 (((T) ⋙ fourierCompactModuleFunctor C.j (Λ) d).obj (op a)) = 𝟙 _ := by
  let M := levelSheaf r (finiteEtale_fibre k A r).1 a
  let u := universal k ℤ_[2] z
  let P := Scheme.pointSmallEtale (𝟙 (Spec (.of K)))
  let Φ := P.sheafFiber (A := ModuleCat.{0} (Λ))
  let := moduleSheafFibreLinear (Λ) P
  have small : modPow k a u • 𝟙 ((chartCompactHigherImage C (Level k a) d).obj M) = 𝟙 _ := by
    rw [show modPow k a u = universal k (ZMod (2^a)) z from change_universal k _ z]
    exact fixed a d z
  have big := congrArg Φ.map (compactHigher_fixed_restrict (modPow k a) C M d u small)
  rw [Functor.map_smul,Φ.map_id] at big
  exact fixedScalarUnderIso (((compactModulePoint C (Λ) d).app ((T).obj (op a))).symm) u big

/-- Comparing compactifications transports the finite-level action itself. -/
theorem regularPhase_towerModelFixed (V : TauCeti.Compactification g)
    (fixed : RegularPhaseFixed (k := k) r V) (hV : CompactModelTower K V.p)
    (hC : CompactModelTower K C.p) (a d : ℕ) (z : k) :
    universal k ℤ_[2] z • 𝟙 (((T) ⋙ fourierCompactModuleFunctor C.j (Λ) d).obj (op a)) = 𝟙 _ := by
  obtain ⟨e⟩ := towerModels_compactGroups V.p V.j (T) (fun m ↦ ⟨2^m.unop,pow_pos (by decide) _,
    fourierIntegralLevelDiagram_annihilator (k := k) r m.unop⟩) C.p C.j
    (V.obj.ι_π.trans C.obj.ι_π.symm) hV hC d
  exact fixedScalarUnderIso (L := Λ) (e.app (op a)) (universal k ℤ_[2] z)
    (regularPhase_absoluteFixedAtLevel (k := k) r V fixed a d z)

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (D : Chart (Alg k) (t+2)) (odd : ringChar k ≠ 2) (i : Fin f)
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "U" => unitChart D (E.freeCoefficientPolynomial h l) i
local notation "s" => Spec.map (CommRingCat.ofHom ((chartMap (U)).comp MvPolynomial.C))
local notation "v" => freeChartProjection (U) f
local notation "P" => MvPolynomial.map (chartMap (U)) (E.freeVariablePolynomial h l)
local notation "H" C:arg d:arg => fourierIntegralLevelDiagram (k := k) (P) ⋙ fourierCompactModuleFunctor (TauCeti.Compactification.j C) (Λ) d

include odd in
/-- At every precision and in every degree, each ground-field deck scalar
acts trivially on a prescribed tower compactification of the unit chart. -/
theorem unitChart_towerModelFixed [Nontrivial (chartRing (U))]
    (C : TauCeti.Compactification ((v) ≫ (s))) (tower : CompactModelTower Ω C.p)
    (a d : ℕ) (z : k) : universal k ℤ_[2] z • 𝟙 ((H C d).obj (op a)) = 𝟙 _ := by
  obtain ⟨V,hV,fixed⟩ := E.unitChart_absoluteTower_action h l D odd i
  exact regularPhase_towerModelFixed (k := k) (K := Ω) (A := Poly (chartRing (U)) f)
    (g := (v) ≫ (s)) (P) C V fixed hV tower a d z

include odd in
/-- For a compact coefficient diagram whose open groups in adjacent degrees
are the specified unit chart groups, the closed quotient induces a true
isomorphism on the nontrivial character of the full limit. -/
theorem unitChart_openExcision [Nontrivial (chartRing (U))]
    (C : TauCeti.Compactification ((v) ≫ (s))) (tower : CompactModelTower Ω C.p)
    {X : Scheme.{0}} (F : ℕᵒᵖ ⥤ ModSheaf X (Λ)) (O : X.Opens) (d : ℕ)
    (identify : ∀ a m : ℕ, (m = d ∨ m = d+1) →
      Nonempty (moduleCohomology (openLocalization O.ι (F.obj (op a))).X₁ m ≅ (H C m).obj (op a)))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsIso ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).map (lim.map (Functor.whiskerRight
      (Functor.whiskerLeft F (openBoundaryQuotient (R := Λ) O)) (fourierModuleCohomologyFunctor X (Λ) d)))) := by
  apply openExcision_of_fixedCharacter F O d _ ι ψ nt
  intro a z m degree x
  let e := (identify a.unop m degree).some
  have eq := fixedScalarUnderIso (L := Λ) e.symm (universal k ℤ_[2] z) (E.unitChart_towerModelFixed h l D odd i C tower a.unop m z)
  exact ConcreteCategory.congr_hom eq x

end DimensionGrowth.Endpoint
