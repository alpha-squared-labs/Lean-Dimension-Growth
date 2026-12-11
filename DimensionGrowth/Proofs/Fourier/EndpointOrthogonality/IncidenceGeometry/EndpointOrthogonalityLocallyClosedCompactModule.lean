/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityCurveBaseChange
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierOpenCoefficientTower

/-! An ambient difference of algebraic sets identifies the actual constructible
cut with the open in its reduced closure, even for reducible domains. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Topology
namespace DimensionGrowth.ConstructiblePhaseModel
open FourierConstructibleCurve EllipticArtinSchreier EtaleCompactSections EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {n : ℕ} {S : Set (Vec (Alg k) n)}
    {v : Vec (Alg k) n → Alg k} (M : ConstructiblePhaseModel (k := k) S v)
local notation "Ω" => Alg k
local notation "A" => fourierComponentRing S

/-- Local closedness on coordinate points suffices to prove openness of the
actual cut in the whole scheme of its reduced closure. -/
theorem isOpen_locus_of_algebraicDifference {X Y : Set (Vec (Alg k) n)}
    (closedX : algebraicSet X) (closedY : algebraicSet Y) (hS : S = X \ Y) : IsOpen M.locus := by
  let W : Set (PrimeSpectrum (A)) := ⋃ p : vanishingIdeal Ω Y,
    (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (vanishingIdeal Ω S) p.1) : Set (PrimeSpectrum (A)))
  have ow : IsOpen W := isOpen_iUnion fun p ↦ (PrimeSpectrum.basicOpen _).isOpen
  have cw : IsConstructible W := (TopologicalSpace.NoetherianSpace.isCompact W).isConstructible ow
  have contain : S ⊆ X := hS ▸ Set.sdiff_subset
  have points (z : zeroLocus Ω (vanishingIdeal Ω S)) : affinePoint S z ∈ W ↔ z.val ∈ S := by
    have inX : z.val ∈ X := by
      rw [← closedX]
      exact zeroLocus_anti_mono (vanishingIdeal_anti_mono contain) z.property
    simp only [W, Set.mem_iUnion]
    change (∃ p : vanishingIdeal Ω Y, eval z.val p.val ≠ 0) ↔ z.val ∈ S
    refine Iff.trans ?_ (Set.ext_iff.mp hS z.val).symm
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨inX,fun y ↦ hp (p.property z.val y)⟩
    · rintro ⟨_,outside⟩
      by_contra! no
      apply outside
      rw [← closedY]
      intro p hp
      exact no ⟨p,hp⟩
  have eq : M.locus = W := Set.Subset.antisymm
    (fourierSchemeDomain_subset_of_closedPoints S M.constructible cw
      (fun z mem ↦ (points z).mpr ((M.membership z).mp mem)))
    (fourierSchemeDomain_subset_of_closedPoints S cw M.constructible
      (fun z mem ↦ (M.membership z).mpr ((points z).mp mem)))
  exact eq ▸ ow

variable [Fintype k]

/-- With the proper-curve field-extension input, the compact module of
a locally closed phase may be computed on its open in any prescribed
compactification of its reduced affine closure. -/
@[no_expose] def compactModuleOnLocallyClosedModel
    {X Y : Set (Vec (Alg k) n)} (closedX : algebraicSet X) (closedY : algebraicSet Y) (hS : S = X \ Y)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (C : TauCeti.Compactification (Spec.algebraMap Ω (A)))
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    letI : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
    letI := ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
    M.compactModule odd ι ψ d ≅ (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (fourierIntegralLevelDiagram (k := k) M.phase ⋙ etaleModuleOpenRestriction M.interiorOpen.ι (Integral k) ⋙
        fourierCompactModuleFunctor (M.interiorOpen.ι ≫ C.j) (Integral k) d)) := by
  letI : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  letI := ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
  let e := M.cut_openCompactDiagram (M.isOpen_locus_of_algebraicDifference closedX closedY hS) C.j d
  exact M.compactModuleOnModel_of_curveBaseChange curves C odd ι ψ d ≪≫
    (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso e)

end DimensionGrowth.ConstructiblePhaseModel
