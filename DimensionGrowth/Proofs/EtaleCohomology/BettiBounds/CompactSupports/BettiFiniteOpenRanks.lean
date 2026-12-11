/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteOpenSupport
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteSupportGerms

/-! The zeroth compact rank of a finite untwisted geometric polynomial
phase is the number of distinct points, for every additive character. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module Opposite
namespace DimensionGrowth
open FourierConstructibleCurve EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
local notation "Ω" => Alg k
local notation "Λ" => Integral k

/-- The numerical identity uses the actual transitions in the chosen open
compactification and allows geometric coefficients and the trivial character. -/
theorem bettiFiniteOpen_rank (S : Set (Vec Ω n)) (P : Poly Ω n) (cx : ∃ b, complexity S b)
    (pt : S.Nonempty) (finite : S.Finite) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    let small := (affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite finite)).trans (by decide : (0 : WithBot ℕ∞) ≤ 1)
    finrank Coeff ((polynomialOpenModel S P cx pt small).compactModule ι ψ 0) = S.ncard := by
  let I := vanishingIdeal Ω S
  let A := fourierComponentRing S
  let r := Ideal.Quotient.mk I P
  let : Nontrivial A := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S pt.choose_spec⟩).toRingHom.domain_nontrivial
  have zero : affineDim S ≤ 0 := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite finite)
  have low : affineDim S ≤ 1 := zero.trans (by decide)
  let W := domainOpen S cx low
  let C := fourierConstructibleCompactification I W
  let π := structureMap S cx low
  have : LocallyOfFiniteType π := by
    change LocallyOfFiniteType (W.ι ≫ Spec.algebraMap Ω _)
    rw [← C.obj.ι_π]
    infer_instance
  have : IsLocallyNoetherian W.toScheme := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsLocallyArtinian W.toScheme := .of_topologicalKrullDim_le_zero
    (W.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans_le zero))
  have : Finite S := finite.to_subtype
  have : Finite W.toScheme := Finite.of_equiv S (bettiFiniteOpenPoints S cx finite)
  let s (x : W.toScheme) := pointOfClosedPoint π x (isClosed_singleton (x := x))
  let u (x : W.toScheme) := s x ≫ C.j
  have here (x : W.toScheme) : u x default = C.j x := by
    change C.j (s x default) = C.j x
    exact congrArg C.j (pointOfClosedPoint_apply ..)
  have overBase (x : W.toScheme) : u x ≫ C.p = 𝟙 _ := by
    change (s x ≫ C.j) ≫ C.p = _
    rw [Category.assoc,C.obj.ι_π]
    exact pointOfClosedPoint_comp π x _
  have (x : W.toScheme) : IsClosedImmersion (u x) := isClosedImmersion_of_comp_eq_id C.p (u x) (overBase x)
  let T := fourierIntegralLevelDiagram (k := k) r ⋙ etaleModuleOpenRestriction W.ι (Λ) ⋙ extensionByZero C.j (Λ)
  have distinct : Function.Injective fun x ↦ u x default := by simpa only [here] using C.j.isOpenEmbedding.injective
  have off (j) (x : C.Xbar) (hx : ∀ i, x ≠ u i default) :
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj (T.obj j)) := by
    apply extensionByZero_boundary
    rintro ⟨y,rfl⟩
    exact hx y (here y).symm
  let cmp := openCharacterCompactDiagram (k := k) r W.ι C.j 0
  let e := (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).mapIso (HasLimit.isoOfNatIso cmp)
  exact e.toLinearEquiv.finrank_eq.trans ((bettiFiniteSupport_specialization_rank u T distinct off
    (fun x ↦ ⟨bettiOpenRegularStalk r W.ι C.j (s x)⟩) (specialize k ι ψ)).trans
    ((Nat.card_congr (bettiFiniteOpenPoints S cx finite).symm).trans (Nat.card_coe_set_eq _)))

end DimensionGrowth
