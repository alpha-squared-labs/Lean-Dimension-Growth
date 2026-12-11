/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierSmoothTopOriginalTrace
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSpaceCoefficientExcision
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularTowerModTwo

/-! The original Fourier tower from exponent-two ordinary cohomology on the
standard affine boundary space and the smooth chart trace. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n e N : ℕ} {S : Set (Vec (Alg k) n)} {P : Poly (Alg k) n}
  (dim : affineDim S = ↑(e+1))
local notation "κ" => Alg k
local notation "A₀" => fourierComponentRing S
local notation "V₀" => Spec (.of (A₀))
local notation "m₀" => ModuleCat.{0} (Integral k)
local notation "r₀" => Ideal.Quotient.mk (vanishingIdeal (κ) S) P
local notation "J₀" => {C | topComponent S C (e+1)}

/-- At precision one, one copy of the two-element group per original top
component bounds the whole fibre. -/
theorem fourierAmbientClosure_embeddingOfAffineBinaryBound
    (M : FourierAmbientCoverModel (k := k) (K := κ) (r₀))
    (y : (J₀) → Fin (e+1) → Poly (κ) n) (t : (J₀) → Fin (e+1)) (g : (J₀) → Poly (κ) (e+1))
    (charts : ∀ C, FourierPhaseProjectionChartData S C.val P (e+1) N C.property.2.1 (y C) (t C) (g C))
    (space : FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin e) (κ)))) 2 e) (trace : FourierFiniteEtaleAffineTrace (κ) (e+1) 2 False) :
    letI := fourierAmbientRing_nontrivial dim
    letI := ((algebraMap (κ) (A₀)).comp (algebraMap k (κ))).toAlgebra
    Nonempty (moduleCohomology (fourierRegularIntegralSheaf (k := k) (r₀) M.base.j 1) (2*(e+1)) ↪ ((J₀) → ZMod 2)) := by
  let := fourierAmbientRing_nontrivial dim
  let := ((algebraMap (κ) (A₀)).comp (algebraMap k (κ))).toAlgebra
  let F := levelSheaf (r₀) (finiteEtale_fibre k (A₀) (r₀)).1 1
  have ann : ((2^1 : ℕ) : Level k 1) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap (ZMod (2^1)) (Level k 1)) (ZMod.natCast_self (2^1))
  let v C := fourierChartInClosure dim C (y C) (g C)
  have : ∀ C, IsOpenImmersion (v C) := fun C ↦ ((charts C).ambientPrincipal dim C.property).choose_spec.choose_spec.2.2.1
  have : Finite (J₀) := (fourier_topComponents_finite S dim).to_subtype
  have : IsOpenImmersion (Sigma.desc v) := isOpenImmersion_sigmaDesc _ v (fourierChartInClosure_disjoint dim y t g charts)
  have : IsLocallyNoetherian M.base.Xbar := LocallyOfFiniteType.isLocallyNoetherian M.base.p
  have : CompactSpace M.base.Xbar := QuasiCompact.compactSpace_of_compactSpace M.base.p
  have : IsNoetherian M.base.Xbar := {}
  have : ∀ C, QuasiCompact (v C ≫ M.base.j) := fun C ↦ by
    have := (v C ≫ M.base.j).isOpenEmbedding.isInducing.noetherianSpace
    infer_instance
  let cut := fourierMarkedUnion_ofAffineAnnihilator dim y t g charts M.base.j M.base.p 2 space F 1
    (coefficientAnnihilator_of_ring F ann) (2*e+1) (by omega)
  have coords := cut.toLinearEquiv.toAddEquiv.trans (compactCohomology_commonModelBranches v M.base.j M.base.p F (2*e))
  change compactCohomology M.base.j F (2*e+2) ≃+
    ∀ C, compactCohomology (v C ≫ M.base.j) ((arithmeticPullback (v C) (ModuleCat.{0} (Level k 1))).obj F) (2*e+2) at coords
  rw [← Nat.mul_succ] at coords
  let f C := ((charts C).ambientTopLevel_modTwoEmbedding dim C.property M trace).some
  exact ⟨coords.toEquiv.toEmbedding.trans
    ⟨fun x C ↦ f C (x C),fun x x' eq ↦ funext fun C ↦ (f C).injective (congrFun eq C)⟩⟩

/-- The actual cut inverse limit vanishes at every nontrivial character
from the trace injection at the single precision two. The cut is only
assumed additive and agrees over the marked union as integral module
sheaves. All transition maps are those of the given functor. -/
theorem fourierAmbientCutCompact_specializeOfAffineBinaryBound
    (M : FourierAmbientCoverModel (k := k) (K := κ) (r₀))
    (y : (J₀) → Fin (e+1) → Poly (κ) n) (t : (J₀) → Fin (e+1)) (g : (J₀) → Poly (κ) (e+1))
    (charts : ∀ C, FourierPhaseProjectionChartData S C.val P (e+1) N C.property.2.1 (y C) (t C) (g C))
    (D : Sheaf (V₀).smallEtaleTopology (m₀) ⥤ Sheaf (V₀).smallEtaleTopology (m₀)) [D.Additive]
    (agrees : ∀ a : ℕ, let E := (fourierAmbientIntegralLevels dim P).obj ⟨a⟩
      let o := Sigma.desc (fun C : (J₀) ↦ fourierChartInClosure dim C (y C) (g C))
      Nonempty ((arithmeticPullback o (m₀)).obj (D.obj E) ≅ (arithmeticPullback o (m₀)).obj E))
    (large : 2^Nat.card (J₀) < ringChar k) (odd : ringChar k ≠ 2)
    (space : FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin e) (κ)))) 2 e) (trace : FourierFiniteEtaleAffineTrace (κ) (e+1) 2 False)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (fourierAmbientCutCompactDiagram (P := P) dim M D (2*(e+1))))) := by
  let := fourierAmbientRing_nontrivial dim
  let := ((algebraMap (κ) (A₀)).comp (algebraMap k (κ))).toAlgebra
  have : Finite (J₀) := (fourier_topComponents_finite S dim).to_subtype
  let E := fourierAmbientIntegralLevels dim P
  let tower := fourierAmbientCutCompactDiagram (P := P) dim M D (2*(e+1))
  let emb := (fourierAmbientClosure_embeddingOfAffineBinaryBound dim M y t g charts space trace).some
  apply fourierRegularTower_specialize_of_modTwoEmbedding (r₀) M.base.j (2*(e+1)) tower _ emb
    (by simpa only [Nat.card_fun,Nat.card_zmod] using large) odd ι ψ nt
  intro c
  have ann := fourierIntegralLevelDiagram_annihilator (k := k) (r₀) c
  let v C := fourierChartInClosure dim C (y C) (g C)
  have : IsOpenImmersion (Sigma.desc v) := by
    have iv (C : (J₀)) : IsOpenImmersion (v C) := ((charts C).ambientPrincipal dim C.property).choose_spec.choose_spec.2.2.1
    exact isOpenImmersion_sigmaDesc _ v (fourierChartInClosure_disjoint dim y t g charts)
  let cmp (G : Sheaf (V₀).smallEtaleTopology (m₀)) (hz : (2^c : ℕ) • 𝟙 G=0) :=
    fourierMarkedUnion_ofAffineAnnihilator dim y t g charts M.base.j M.base.p 2 space G c hz (2*e+1) (by omega)
  change Nonempty ((fourierCompactModuleFunctor M.base.j (Integral k) (2*(e+1))).obj (D.obj (E.obj ⟨c⟩)) ≅ _)
  rw [show 2*(e+1)=(2*e+1)+1 by omega]
  exact ⟨cmp _ (coefficientAnnihilator_map D ann) ≪≫
    (fourierCompactModuleFunctor (Sigma.desc v ≫ M.base.j) (Integral k) _).mapIso (agrees c).some ≪≫
    (cmp _ ann).symm⟩

end DimensionGrowth
