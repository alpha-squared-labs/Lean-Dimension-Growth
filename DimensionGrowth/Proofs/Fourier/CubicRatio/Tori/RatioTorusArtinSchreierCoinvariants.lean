/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioAffineArtinSchreierCharacter
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioTwistedCoinvariants
import all DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioGeometricFundamentalGroup

/-! Deck detection and twisted coinvariant vanishing on either actual ratio
curve, for the finite étale character of its affine phase algebra. -/

public noncomputable section
open CategoryTheory CommAlgCat Polynomial
namespace DimensionGrowth
open ArtinSchreierTwist

variable {K : Type} [Field K] (U : K) (conic : Bool)
local notation "R" => LaurentPolynomial K
local notation "S" => ratioTorusSource (k:=K) U conic
variable [IsDomain (ratioTorusSource U conic)]
local notation "E" => FractionRing (S)
local notation "Ω" => AlgebraicClosure (E)
set_option quotPrecheck false in
local notation "τ" => IsFractionRing.ringEquivOfRingEquiv (K:=(E)) (L:=(E)) (ratioTorusDeck U conic).toRingEquiv

variable {k : Type} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
  [Algebra k (LaurentPolynomial K)]
  {C : Type*} [Field C]

local notation "π" => finiteEtale_fiberMap (R) (S) (Ω)
local notation "post" => finiteEtale_fiberPostcomp (S) (Ω)

/-- Conjugation of the affine fibre action changes the original finite-field
character once every nonzero trace multiple of the affine deck difference
has nontrivial Artin–Schreier class at the generic point. -/
theorem ratioTorus_affinePhaseCharacter_moved (r : S) (o : Cover k r →ₐ[S] (Ω))
    (ψ : AddChar k C) (nt : ψ≠1)
    (irr : ∀ h : k,h≠0 → Irreducible (X^p-X-Polynomial.C (algebraMap k (E) h *
      algebraMap (S) (E) (ratioTorusDeck U conic r-r)) : (E)[X])) :
    ∃ g : (Ω) ≃ₐ[S] (Ω),affinePhaseCharacter k (Ω) r o ψ (post (ratioTorusDeckConjugate U conic g)) ≠
      affinePhaseCharacter k (Ω) r o ψ (post g) := by
  let : CharP (E) p := charP_of_injective_algebraMap (algebraMap k (E)).injective p
  let δ := ratioTorusGeometricDeck U conic
  have over (x : E) : δ (algebraMap (E) (Ω) x)=algebraMap (E) (Ω) ((τ) x) := by
    unfold δ ratioTorusGeometricDeck
    rw [IsAlgClosure.equivOfEquiv_algebraMap]
  have fixed (v : k) : (τ) (algebraMap k (E) v)=algebraMap k (E) v := by
    rw [IsScalarTower.algebraMap_apply k (S) (E),IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    change algebraMap (S) (E) (ratioTorusDeck U conic (algebraMap k (S) v))=_
    rw [IsScalarTower.algebraMap_apply k (R) (S),AlgEquiv.commutes]
  let z := affinePhaseRoot k (Ω) r o
  have root : z.val^Fintype.card k-z.val=algebraMap (E) (Ω) (algebraMap (S) (E) r) := by
    rw [←IsScalarTower.algebraMap_apply];exact z.property
  have diff : (τ) (algebraMap (S) (E) r)-algebraMap (S) (E) r =
      algebraMap (S) (E) (ratioTorusDeck U conic r-r) := by
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap,map_sub]
    rfl
  obtain ⟨g,h,conj,moved⟩ := ratioAS_nontrivialCharacter_moved (τ) δ over fixed root ψ nt
    (fun c hc ↦ by rw [diff];exact irr c hc)
  have eq : ratioTorusDeckConjugate U conic (g.restrictScalars (S))=h.restrictScalars (S) := by
    ext x
    change δ (g (δ.symm x))=h x
    simpa using (conj (δ.symm x)).symm
  refine ⟨g.restrictScalars (S),?_⟩
  rw [eq,affinePhaseCharacter_postcomp,affinePhaseCharacter_postcomp]
  exact moved

/-- The actual affine phase twist has zero coinvariants under the same
generic Artin–Schreier test. -/
theorem ratioTorus_affinePhaseCoinvariants [IsAlgClosed K] (nU : U≠0) (odd : (2:K)≠0)
    (r : S) (o : Cover k r →ₐ[S] (Ω)) (ψ : AddChar k C) (nt : ψ≠1)
    (irr : ∀ h : k,h≠0 → Irreducible (X^p-X-Polynomial.C (algebraMap k (E) h *
      algebraMap (S) (E) (ratioTorusDeck U conic r-r)) : (E)[X]))
    {V : Type*} [AddCommGroup V] [Module C V]
    (M : Representation C (Aut (FiniteEtale.fiber.{0} (R) (Ω))) V)
    (T : Representation C (Aut (FiniteEtale.fiber.{0} (S) (Ω))) V)
    (tw : ∀ g x,T g x=(affinePhaseCharacter k (Ω) r o ψ g:C) • M (π g) x) :
    Subsingleton T.Coinvariants :=
  ratioTorus_twistedCoinvariants U conic nU odd M _ T tw
    (ratioTorus_affinePhaseCharacter_moved U conic r o ψ nt irr)

local notation "ρ" => AdjoinRoot.root (X ^ 2 - (X - Polynomial.C (ratioTorusCoefficient U conic)))

/-- The representation on the same vector space obtained by pulling back
from the torus and twisting by the affine phase character. -/
def ratioTorus_affineTwistedPullback
    {V : Type*} [AddCommGroup V] [Module C V] (r : S) (ψ : AddChar k C)
    (M : Representation C (Aut (FiniteEtale.fiber.{0} (R) (Ω))) V) :
    Representation C (Aut (FiniteEtale.fiber.{0} (S) (Ω))) V where
  toFun g := (affinePhaseCharacter k (Ω) r (affinePhaseLift k (Ω) r) ψ g:C) • M (π g)
  map_one' := by rw [map_one,map_one,map_one,Units.val_one,one_smul]
  map_mul' g h := by
    ext v
    simp only [map_mul,Units.val_mul,LinearMap.smul_apply,mul_apply_eq_comp,map_smul,smul_smul]
    exact congrArg (fun a : C ↦ a • _) (mul_comm _ _)

/-- For the actual phase κρ this reduces to the Artin–Schreier obstruction
of the explicit function hκ(1−2ρ) in the ratio function field. The
geometric lift and the twisted representation are constructed canonically. -/
theorem ratioTorus_kappaRootCoinvariants [IsAlgClosed K] (nU : U≠0) (odd : (2:K)≠0)
    (κ : R) (ψ : AddChar k C) (nt : ψ≠1)
    (nonzeroClass : ∀ h : k,h≠0 → ∀ w : E,w^p-w≠algebraMap k (E) h *
      algebraMap (S) (E) (algebraMap (R) (S) κ * (1-2*(ρ))))
    {V : Type*} [AddCommGroup V] [Module C V]
    (M : Representation C (Aut (FiniteEtale.fiber.{0} (R) (Ω))) V) :
    Subsingleton (ratioTorus_affineTwistedPullback U conic (algebraMap (R) (S) κ * (ρ)) ψ M).Coinvariants := by
  let : CharP (E) p := charP_of_injective_algebraMap (algebraMap k (E)).injective p
  apply ratioTorus_affinePhaseCoinvariants U conic nU odd _ (affinePhaseLift k (Ω) _) ψ nt _ M _ (fun _ _ ↦ rfl)
  intro h hn
  have d : ratioTorusDeck U conic (algebraMap (R) (S) κ * (ρ)) - algebraMap (R) (S) κ * (ρ) =
      algebraMap (R) (S) κ * (1-2*(ρ)) := by
    rw [map_mul,AlgEquiv.commutes,ratioTorusDeck_root]
    ring
  rw [d]
  exact TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C p (nonzeroClass h hn)

end DimensionGrowth
