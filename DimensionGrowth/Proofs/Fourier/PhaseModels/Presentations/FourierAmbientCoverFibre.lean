/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierAmbientCoverUniform
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierAmbientCoverProducts
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalBoundaryExcision

/-! The leading cohomology group of the original polynomial phase on the
whole reduced fibre closure. Both geometric inputs are stated on actual
sheaves, and all finite levels use the same compactification. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {n e N : ℕ}
  {S : Set (Vec (Alg k) n)} {P : Poly (Alg k) n} (dim : affineDim S = ↑(e+1))
local notation "κ" => Alg k
local notation "A₀" => fourierComponentRing S
local notation "r₀" => Ideal.Quotient.mk (vanishingIdeal (κ) S) P
local notation "J₀" => {C | topComponent S C (e+1)}

omit [Fintype k] in
include dim in
theorem fourierAmbientRing_nontrivial : Nontrivial (A₀) := by
  cases subsingleton_or_nontrivial (A₀) with
  | inl trivial =>
    rw [affineDim,ringKrullDim_eq_bot_of_subsingleton] at dim
    exact (WithBot.bot_ne_coe dim).elim
  | inr h => exact h


local notation "Λ" a:arg => Level k a
local notation "L" a:arg => levelSheaf (r₀) (finiteEtale_fibre k (A₀) (r₀)).1 a

/-- The original phase sheaf on the affine closure gives one cyclic group per
top-dimensional component at each precision. The inverse limit uses the
actual sheaf reductions on this same proper model. -/
def FourierAmbientClosureTop (M : FourierAmbientCoverModel (k := k) (K := κ) (r₀)) : Prop :=
  letI := fourierAmbientRing_nontrivial dim
  letI := ((algebraMap (κ) (A₀)).comp (algebraMap k (κ))).toAlgebra
  (∀ a, Nonempty (compactCohomology M.base.j (L a) (2*(e+1)) ≃+ ((J₀) → ZMod (2^a)))) ∧
  ∀ (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ), ψ ≠ 1 →
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (fourierOpenAdicDiagram (k := k) (r₀) (𝟙 _) M.base.j (2*(e+1)))))

theorem fourierAmbientClosure_phaseTop (M : FourierAmbientCoverModel (k := k) (K := κ) (r₀))
    (y : (J₀) → Fin (e+1) → Poly (κ) n) (t : (J₀) → Fin (e+1)) (g : (J₀) → Poly (κ) (e+1))
    (charts : ∀ C, FourierPhaseProjectionChartData S C.val P (e+1) N C.property.2.1 (y C) (t C) (g C))
    (actual : ∀ C, FourierAmbientChartCohomology (P := P) (y := y C) (g := g C) dim C.property M)
    (bound : FourierFiniteTypeDimensionBound (κ) e) (degree : FourierStacksExtTopDegree (κ) (e+1))
    (large : 2^Nat.card (J₀) < ringChar k) : FourierAmbientClosureTop dim M := by
  letI := fourierAmbientRing_nontrivial dim
  letI := ((algebraMap (κ) (A₀)).comp (algebraMap k (κ))).toAlgebra
  have : Finite (J₀) := (fourier_topComponents_finite S dim).to_subtype
  let v (C : (J₀)) := fourierChartInClosure dim C (y C) (g C)
  have : ∀ C, IsOpenImmersion (v C) := fun C ↦ ((charts C).ambientPrincipal dim C.property).choose_spec.choose_spec.2.2.1
  have cyclic (C : (J₀)) (a : ℕ) : Nonempty (compactCohomology (v C ≫ M.base.j)
      ((arithmeticPullback (v C) (ModuleCat.{0} (Λ a))).obj (L a)) (2*(e+1)) ≃+ ZMod (2^a)) := by
    obtain ⟨db,opn,_,group⟩ := (actual C).1
    exact group degree a
  have groups (a : ℕ) : Nonempty (compactCohomology M.base.j (L a) (2*(e+1)) ≃+ ((J₀) → ZMod (2^a))) := by
    have ann : ((2^a : ℕ) : (Λ a)) = 0 := by
      simpa only [map_natCast,map_zero] using
        congrArg (algebraMap (ZMod (2^a)) (Λ a)) (ZMod.natCast_self (2^a))
    have coords := fourierOriginalClosure_compactProduct dim y t g charts M.base.j M.base.p bound
      (L a) (2^a) (by positivity) ann (2*e) le_rfl
    rw [← Nat.mul_succ] at coords
    exact ⟨coords.trans (AddEquiv.piCongrRight fun C ↦ (cyclic C a).some)⟩
  refine ⟨groups,?_⟩
  intro ι ψ nt
  apply fourierOpenAdic_specialize_of_chartProduct (J := (J₀)) (r₀) (𝟙 _) M.base.j (2*(e+1))
    (fun a _ ↦ ZMod (2^a)) _ (fun _ _ ↦ ⟨AddEquiv.refl _⟩) large ι ψ nt
  intro a
  let H := extensionByZero M.base.j (Λ a) ⋙ sheafCompose M.base.Xbar.smallEtaleTopology
    (forget₂ (ModuleCat.{0} (Λ a)) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} _ (2*(e+1))
  let pull (f : Spec (.of (A₀)) ⟶ Spec (.of (A₀))) :=
    (arithmeticPullback f (ModuleCat.{0} (Λ a))).obj (L a)
  have idmap : 𝟙 (Spec (.of (A₀))) = Spec.map (CommRingCat.ofHom (RingHom.id (A₀))) := (Spec.map_id _).symm
  let idIso := eqToIso (congrArg pull idmap) ≪≫ EndpointOrthogonality.characterPullback (universal k (ZMod (2^a)))
    (RingHom.id (A₀)) (fun _ ↦ rfl) (r₀) (r₀) rfl
  exact ⟨(H.mapIso idIso).addCommGroupIsoToAddEquiv.trans (groups a).some⟩

/-- A size bound fixes the characteristic threshold before the field and the
fibre are chosen. The one proper model works for the finite group calculation
and all nontrivial complex specializations. -/
theorem fourier_uniformOriginalAmbientClosureTop (b : ℕ) :
    ∃ N, ∀ (k : Type) [Field k] [Fintype k], N < ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m), T.size b → ∀ z w (e : ℕ),
        ∀ dim : affineDim (T.domain z) = ↑(e+1), w ∉ T.levelExceptions (e+1) z →
        let S := T.domain z
        let P := T.phasePolynomial z w
        ∃ M : FourierAmbientCoverModel (k := k) (K := Alg k) (Ideal.Quotient.mk (vanishingIdeal (Alg k) S) P),
          FourierFiniteTypeDimensionBound (Alg k) e → FourierStacksExtTopDegree (Alg k) (e+1) →
            FourierAmbientClosureTop (P := P) dim M := by
  obtain ⟨N,charts⟩ := fourier_uniformOriginalAmbientCover b
  obtain ⟨D,count⟩ := Twists.fourierTopComponentThreshold b
  refine ⟨max N D,?_⟩
  intro k _ _ high p n m T size z w e dim out S P
  obtain ⟨M,y,t,g,_,data⟩ := charts k ((le_max_left ..).trans_lt high) p n m T size z w e dim out
  exact ⟨M,fun bound degree ↦ fourierAmbientClosure_phaseTop dim M y t g (fun C ↦ (data C).1)
    (fun C ↦ (data C).2.2) bound degree (count k ((le_max_right ..).trans_lt high) p n m T size z (e+1) dim)⟩

end DimensionGrowth
