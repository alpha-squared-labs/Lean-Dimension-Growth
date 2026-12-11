/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreRelative
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioRationalCompactLeray
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoordinateRanks

/-! Compact Leray for the first-coordinate integral and a base of
dimension at most two. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
namespace DimensionGrowth.RegularTernaryCentre
open EndpointOrthogonality ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections EtaleLinearHom BettiPhaseGraph KummerSign
  EllipticArtinSchreier EtaleBaseChange
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k P K : Type} [Field k] [Fintype k] [CommRing P] [IsDomain P] [Algebra k P]
    [Field K] [IsAlgClosed K] [NeZero (2 : K)] (a d : P)
local notation "D" => lineMask a d
local notation "A" => Localization.Away (D)
local notation "t" => algebraMap (Polynomial P) (A) X
local notation "Λ" => Integral k
variable [Algebra k (Localization.Away (lineMask a d))]

/-- On the product chart over a surface, the geometric signed rank in
degree six vanishes for every frequency, every additive phase and each
compactification of the composite. -/
theorem lineProjection_topRank (odd : ringChar k ≠ 2) (m : ℕ) (hm : Odd m)
    (r : A) (et : Algebra.Etale (A) (Cover ((t)^m))) (nz : lineMask a d ≠ 0)
    (g : Spec (.of P) ⟶ Spec (.of K)) (base : TauCeti.Compactification g)
    (dim : topologicalKrullDim (Spec (.of P) : Scheme.{0}) ≤ (2:ℕ))
    (C₀ : TauCeti.Compactification (parameterStructure (D) ≫ g))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    letI := Localization.Away.isDomain nz
    compactTowerRank C₀.j (signedTower (k:=k) r ((t)^m) et) ι ψ 6 = 0 := by
  let := Localization.Away.isDomain nz
  let T := signedTower (k:=k) r ((t)^m) et
  let L := parameterCompactification P (D)
  let H (q : ℕ) := chartCompactHigherImage L (Λ) q
  let G (i : ℕ) := fourierCompactModuleFunctor base.j (Λ) i
  have ann (a : ℕᵒᵖ) : 2^a.unop • 𝟙 (T.obj a) = 0 := coefficientAnnihilator_map
    (tensorCoefficientRight (signSheaf ((t)^m) et (Λ))) (fourierIntegralLevelDiagram_annihilator (k:=k) r a.unop)
  have rows (x : ℕᵒᵖ) (q : ℕ) (_ : q ≤ 6) : ∀ w : (G (6-q)).obj ((H q).obj (T.obj x)), (2 : ℕ) • w = 0 := by
    by_cases low : q < 2
    · have kill := coefficientAnnihilator_map ((push L.p (Λ)).rightDerived q)
        (coefficientAnnihilator_map (extensionByZero L.j (Λ)) (ann x))
      have van : Subsingleton ((G (6-q)).obj ((H q).obj (T.obj x))) :=
        fourierCompactCohomology_above_dimension base.j base.p _ kill dim (by omega)
      exact fun _ ↦ @Subsingleton.elim _ van _ _
    · have kill : (2:ℕ) • 𝟙 ((G (6-q)).obj ((H q).obj (T.obj x))) = 0 := coefficientAnnihilator_map (G (6-q))
        (lineProjection_higher_annihilated a d odd m hm r et L x.unop q (by omega))
      intro w
      have val := congrArg (fun h ↦ ModuleCat.Hom.hom h w) kill
      simp only [ModuleCat.hom_nsmul,LinearMap.smul_apply,ModuleCat.hom_zero,LinearMap.zero_apply] at val
      exact val
  have z := RatioLeray.compactDiagonal_specializes (parameterStructure (D)) g L base C₀ T
    (fun x ↦ ⟨2^x.unop,pow_pos (by decide) _,ann x⟩) 6 2 rows (specialize k ι ψ) (by norm_num)
  have := ModuleCat.isZero_iff_subsingleton.mp z
  exact Module.finrank_zero_of_subsingleton

end DimensionGrowth.RegularTernaryCentre
