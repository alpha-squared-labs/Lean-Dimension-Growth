/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenCharacterTower
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointLocallyClosed
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.GeometricPolynomialCompactModule

/-! A single integral open-locus construction for both dimension branches
of the geometric polynomial compact module on a locally closed phase. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth
open EndpointOrthogonality EtaleLinearHom EtaleCompactSections FourierConstructibleCurve
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n : ℕ} {S : Set (Vec (Alg k) n)} {v : Vec (Alg k) n → Alg k}
local notation "Ω" => Alg k
local notation "A₀" => fourierComponentRing S
local notation "Λ" => Integral k
local notation "g₀" => Spec.algebraMap Ω (A₀)

namespace ConstructiblePhaseModel
variable (M : ConstructiblePhaseModel (k := k) S v)

/-- The open model on the original coordinates of a locally closed phase. -/
def toOpenPhaseModel (h : IsOpen M.locus) : OpenPhaseModel S v where
  inhabitedDomain := M.inhabitedDomain
  locus := M.interiorOpen
  membership z := by
    change affinePoint S z ∈ interior M.locus ↔ z.val ∈ S
    rw [h.interior_eq]
    exact M.membership z
  phase := M.phase
  evaluation_eq := M.evaluation_eq

/-- The geometric polynomial coefficient module on a prescribed proper
model of the open in the reduced closure, at the original precision maps. -/
abbrev openModelCompactModule (C : TauCeti.Compactification (M.interiorOpen.ι ≫ (g₀)))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) : ModuleCat.{0} Coeff :=
  letI : Nontrivial (A₀) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  letI := ((algebraMap Ω (A₀)).comp (algebraMap k Ω)).toAlgebra
  (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit
    (fourierIntegralLevelDiagram (k := k) M.phase ⋙ etaleModuleOpenRestriction M.interiorOpen.ι (Λ) ⋙
      fourierCompactModuleFunctor C.j (Λ) d))

/-- Change the open compactification while retaining its original
inverse system and its fixed coefficient embedding. -/
@[no_expose] def openModelCompactComparison
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (C D : TauCeti.Compactification (M.interiorOpen.ι ≫ (g₀)))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    M.openModelCompactModule C ι ψ d ≅ M.openModelCompactModule D ι ψ d := by
  letI : Nontrivial (A₀) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  letI := ((algebraMap Ω (A₀)).comp (algebraMap k Ω)).toAlgebra
  let R := etaleModuleOpenRestriction M.interiorOpen.ι (Λ)
  let T := fourierIntegralLevelDiagram (k := k) M.phase
  have : R.Additive := R.additive_of_preserves_binary_products
  let e := (compactModels_of_baseChange C D (T ⋙ R) (fun a ↦ ⟨2^a.unop,pow_pos (by decide) _,
    coefficientAnnihilator_map R (fourierIntegralLevelDiagram_annihilator (k := k) M.phase a.unop)⟩)
    (fun q _ ↦ properBaseChange_of_curves curves q) (fun q _ ↦ properBaseChange_of_curves curves q) d).some
  exact (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso e)

/-- Both definitions of geometric cohomology on a locally closed phase
admit one and the same open integral compact model. -/
theorem geometricOpenModels_agree (h : IsOpen M.locus)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (C : TauCeti.Compactification (M.interiorOpen.ι ≫ (g₀)))
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    Nonempty ((M.toOpenPhaseModel h).compactModule ι ψ d ≅ M.openModelCompactModule C ι ψ d) ∧
    Nonempty (M.compactModule odd ι ψ d ≅ M.openModelCompactModule C ι ψ d) := by
  let : Nontrivial (A₀) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  let : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  let := ((algebraMap Ω (A₀)).comp (algebraMap k Ω)).toAlgebra
  let j := M.interiorOpen.ι
  let L := fourierConstructibleCompactification (vanishingIdeal Ω S) M.interiorOpen
  let N := (fourierAmbientCoverModel (k := k) (K := Ω) M.phase).base
  let V := TauCeti.Compactification.ofHom (j ≫ N.j) N.p (by rw [Category.assoc,N.obj.ι_π])
  let e := openCharacterCompactDiagram (k := k) M.phase j L.j d
  refine ⟨⟨(ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso e) ≪≫
    M.openModelCompactComparison curves L C ι ψ d⟩,?_⟩
  exact ⟨M.compactModule_openIso h odd ι ψ d ≪≫ M.openModelCompactComparison curves V C ι ψ d⟩

end ConstructiblePhaseModel

/-- In every fibre dimension the actual geometric polynomial compact
module can be calculated on any independently prescribed compactification
of the original nonempty locally closed domain, under Stacks 0A59. -/
theorem geometricPolynomialCompactModule_onOpenModel (P : Poly Ω n)
    (cx : ∃ b, complexity S b) (pt : S.Nonempty) {X Y : Set (Vec Ω n)}
    (closedX : algebraicSet X) (closedY : algebraicSet Y) (hS : S = X \ Y)
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0}) :
    let M := polynomialConstructibleModel S P cx pt
    ∀ (C : TauCeti.Compactification (M.interiorOpen.ι ≫ (g₀))) (odd : ringChar k ≠ 2)
      (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ),
      Nonempty (geometricPolynomialCompactModule S P cx odd ι ψ d ≅ M.openModelCompactModule C ι ψ d) := by
  classical
  intro M C odd ι ψ d
  let h := M.isOpen_locus_of_algebraicDifference closedX closedY hS
  obtain ⟨lowModel,highModel⟩ := M.geometricOpenModels_agree h curves C odd ι ψ d
  by_cases low : affineDim S ≤ 1
  · rw [geometricPolynomialCompactModule,dite_eq_left pt,dite_eq_left low,
      Subsingleton.elim (polynomialOpenModel S P cx pt low) (M.toOpenPhaseModel h)]
    exact lowModel
  · rw [geometricPolynomialCompactModule,dite_eq_left pt,dite_eq_right low]
    exact highModel

end DimensionGrowth
