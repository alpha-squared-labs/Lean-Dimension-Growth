/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveLowerConductor
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveLowerConductor
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticValuationWild

/-! Positive inertia on the common residual cover. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory Module TauCeti.IsLocalRing
open scoped WithZero Classical ENNReal
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Local
variable {F N S V : Type} [Field F] [Field N] [Algebra F N] [Field S] [AddCommGroup V] [Module S V]
    (w : Valuation N ℤᵐ⁰) (τ : Representation S (Gal(N/F)) V)

private theorem lowerGroup_antitone {i j : ℕ} (h : i ≤ j) :
    lowerGroup F w j ≤ lowerGroup F w i := by
  apply Subgroup.map_mono
  intro g hg x
  exact Ideal.pow_le_pow_right (Nat.succ_le_succ h) (hg x)

private theorem fixedCodim_zero_iff [FiniteDimensional S V] (H : Subgroup (Gal(N/F))) :
    inertiaFixedCodim τ H = 0 ↔ H ≤ τ.ker := by
  unfold inertiaFixedCodim
  set Z := Representation.invariants (τ.comp H.subtype)
  have eq : Z = ⊤ ↔ H ≤ τ.ker := by
    constructor
    · intro h g hg
      apply LinearMap.ext
      intro x
      have hx : x ∈ Z := h ▸ Submodule.mem_top
      exact hx ⟨g,hg⟩
    · intro h
      apply top_unique
      intro x _ g
      change τ g.val x = x
      rw [show τ g.val = 1 from h g.property]
      rfl
  by_cases h : Z = ⊤
  · apply iff_of_true _ (eq.mp h)
    rw [h,finrank_top,Nat.sub_self]
  · have lt := Submodule.finrank_lt h
    exact iff_of_false (by omega) (fun hc ↦ h (eq.mpr hc))

private theorem wildKer_of_coprime_exponent [FiniteDimensional F N] {p n : ℕ} [Fact p.Prime] [CharP N p]
    (nw : Function.Surjective w) (prime : p.Coprime n) (exp : ∀ g, τ g ^ n = 1) :
    lowerGroup F w 1 ≤ τ.ker := by
  intro g hg
  obtain ⟨k,ord⟩ := lowerOne_isPGroup (F:=F) (p:=p) w nw (⟨g,hg⟩ : lowerGroup F w 1)
  have hp : τ g ^ (p^k) = 1 := by
    rw [←map_pow,show g^(p^k)=1 from congrArg Subtype.val ord,map_one]
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (prime.pow_left k)
    (orderOf_dvd_of_pow_eq_one hp) (orderOf_dvd_of_pow_eq_one (exp g)))

/-- The finite lower conductor of a tame representation vanishes for every cutoff. -/
theorem lowerConductorSum_zero_of_wildKernel [FiniteDimensional F N] [FiniteDimensional S V]
    (tame : lowerGroup F w 1 ≤ τ.ker) (m : ℕ) : lowerConductorSum w τ m = 0 := by
  unfold lowerConductorSum
  apply Finset.sum_eq_zero
  intro i _
  rw [(fixedCodim_zero_iff τ _).mpr ((lowerGroup_antitone w (by omega : 1 ≤ i+1)).trans tame)]
  simp

/-- For a finite-dimensional representation the conductor vanishes exactly when the first
positive lower group acts trivially. The first lower interval has strictly positive length. -/
theorem quotientUpperSwan_zero_iff_wildKernel [FiniteDimensional F N] [FiniteDimensional S V]
    (nw : Function.Surjective w) :
    quotientUpperSwan F w τ = 0 ↔ lowerGroup F w 1 ≤ τ.ker := by
  obtain ⟨m,cut⟩ := exists_lowerConductorCutoff (F:=F) w nw
  have stop : lowerGroup F w (m+1) = ⊥ := eq_bot_iff.mpr ((lowerGroup_antitone w (Nat.le_succ m)).trans cut.le)
  rw [quotientUpperSwan_eq_lowerConductorSum w τ (m+1) stop]
  refine ⟨?_,fun h ↦ lowerConductorSum_zero_of_wildKernel w τ h _⟩
  intro zero
  unfold lowerConductorSum at zero
  have term := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i∈Finset.range (m+1)) ↦ bot_le)).mp zero 0 (by simp)
  let O := w.valuationSubring
  let G := O.decompositionSubgroup F
  have pos : 0 < (Nat.card (ramificationGroup G O (1:ℤ)):ℝ) / Nat.card (ramificationGroup G O (0:ℤ)) :=
    div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)
  have nonzero := (ENNReal.ofReal_pos.mpr pos).ne'
  apply (fixedCodim_zero_iff τ _).mp
  exact_mod_cast (mul_eq_zero.mp term).resolve_right nonzero

end Local

attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {L : E.curveSystem k P} {Q : CurveReduction E L} (D : DescendedCurveCohomology Q)
    (C : CommonConductorCover Q)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "F₀" => RatFunc (Alg k)
variable {M : Type} [AddCommGroup M] [Module (IsLocalRing.ResidueField Q.R) M] [FiniteDimensional (IsLocalRing.ResidueField Q.R) M]
    {σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) M} (h : GenericSubquotient (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ) σ)

omit [FiniteDimensional (IsLocalRing.ResidueField Q.R) M] in
/-- Prime-to-p global monodromy gives trivial action of positive inertia at every marked point,
on the same finite Galois cover as the residual conductor test. -/
theorem CommonConductorCover.wildKernel_of_coprime (prime : (ringChar k).Coprime (Nat.card σ.asGroupHom.range))
    (x : P) : lowerGroup (F₀) (C.w x) 1 ≤ (C.action h).ker := by
  let p := ringChar k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : CharP (Alg k) p := charP_of_injective_algebraMap (algebraMap k (Alg k)).injective p
  have : CharP (F₀) p := charP_of_injective_algebraMap (algebraMap (Alg k) (F₀)).injective p
  have : CharP C.N p := charP_of_injective_algebraMap (algebraMap (F₀) C.N).injective p
  apply wildKer_of_coprime_exponent (C.w x) (C.action h) (C.normalized x) prime
  intro g
  let π : GeometricGroup (Alg k) →* Gal(C.N/(F₀)) := AlgEquiv.restrictNormalHom C.N
  have onto : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective _
  obtain ⟨a,rfl⟩ := onto g
  have fac : (C.action h) (AlgEquiv.restrictNormalHom C.N a) = σ a := DFunLike.congr_fun (C.action_comp h) a
  rw [fac]
  exact congrArg (fun z : σ.asGroupHom.range ↦ (z.val.val : Module.End (κ) M))
    (pow_card_eq_one' (x:=σ.asGroupHom.rangeRestrict a))

include D C h in
/-- Vanishing of the actual absolute Swan conductor for every prime-to-p residual constituent. -/
theorem CommonConductorCover.swan_zero_of_coprime (prime : (ringChar k).Coprime (Nat.card σ.asGroupHom.range))
    (x : P) : coefficientSwan (Q.O x) σ = 0 := by
  rw [C.swan_eq_lowerSum D h]
  exact lowerConductorSum_zero_of_wildKernel _ _ (C.wildKernel_of_coprime h prime x) _

include D h in
/-- The support of the absolute Swan divisor on the specified punctures is detected
by the first lower group of the one chosen common cover, for every residual factor. -/
theorem CommonConductorCover.swan_zero_iff_wildKernel (x : P) :
    coefficientSwan (Q.O x) σ = 0 ↔ lowerGroup (F₀) (C.w x) 1 ≤ (C.action h).ker := by
  rw [C.swan D h x,quotientUpperSwan_zero_iff_wildKernel _ _ (C.normalized x)]

/-- The first-rank test for locally tame constituents has no conductor terms, including
when the global image has p-torsion but none of the positive inertia acts. -/
theorem CommonConductorCover.lowerRank_iff_of_tame (A : GenericCurveLocalSystem (Alg k) D.u σ)
    (tame : ∀ x : P,lowerGroup (F₀) (C.w x) 1 ≤ (C.action h).ker) :
    C.lowerRank D A h ↔ (finrank (κ) ((fourierCompactModuleFunctor D.u (κ) 1).obj A.F):ℝ) =
      (finrank (κ) M:ℝ) * (Nat.card (punctures (Alg k) D.u)-2) := by
  let := Fintype.ofEquiv P D.boundary
  unfold CommonConductorCover.lowerRank
  simp only [lowerConductorSum_zero_of_wildKernel _ _ (tame _) _,ENNReal.toReal_zero,
    Finset.sum_const_zero,add_zero]

end DimensionGrowth.Fourier
