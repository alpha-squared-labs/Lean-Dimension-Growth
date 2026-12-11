/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierReducedPolynomialConductor
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveLowerConductor
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveLowerConductor
public import StacksFrontier.RingTheory.DiscreteValuationRing.ArtinSchreierInertia
import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateResidue
import TauCeti.RingTheory.Valuation.Discrete.PowerSubSelf
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.RingTheory.Valuation.Galois
import TauCeti.RingTheory.Valuation.RamificationGroup

/-! Local Swan conductors of rational Artin–Schreier phases at geometric places. -/
public noncomputable section
open scoped WithZero IntermediateField
open AlgebraicGeometry Module
namespace DimensionGrowth.Fourier
open ArtinSchreierInfinity ArtinSchreierTwist EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Local
variable {S k F Ω : Type} [Field S] [Field k] [Fintype k] [Field F] [Field Ω]
    [Algebra k F] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω] [IsGalois F Ω]
variable (v : Valuation F ℤᵐ⁰) (O : ValuationSubring Ω)
    (above : O.comap (algebraMap F Ω) = v.valuationSubring)

include above in
/-- At a regular point of a rational phase, the given absolute character is unramified. -/
theorem rationalCharacterSwan_regular (ψ : AddChar k S) {f : F} {z : Ω}
    (root : z^Fintype.card k-z = algebraMap F Ω f) (regular : f ∈ v.valuationSubring) :
    coefficientSwan O (characterLine (character ψ root)) = 0 := by
  apply characterSwan_zero_of_unramified
  have mem : algebraMap F Ω f ∈ O := (SetLike.ext_iff.mp above f).mpr regular
  have h := inertia_le_character_ker ψ root O.valuation ((O.valuation_le_one_iff _).mpr mem)
  rwa [O.valuationSubring_valuation] at h

variable {p : ℕ} [hp : Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
variable (nv : Function.Surjective v) [IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring)]

include above nv in
/-- At a pole of order prime to the characteristic, the absolute Swan conductor
of the given finite-field character is exactly its pole order, for every prolongation. -/
theorem rationalCharacterSwan_pole (ψ : AddChar k S) (nt : ψ ≠ 1) {f : F} {z : Ω}
    (root : z ^ Fintype.card k - z = algebraMap F Ω f) {m : ℕ}
    (pos : 0 < m) (cop : p.Coprime m) (pole : v.ord f = -(m:ℤ)) :
    coefficientSwan O (characterLine (character ψ root)) = m := by
  obtain ⟨θ,h,ntθ,nh,factor⟩ := finiteField_trace_factor (p := p) ψ nt
  let L := F⟮traceRoot p h z⟯
  obtain ⟨normal,χ,nonχ,_,factorχ,w,nw,overv,degree,_,lower,_⟩ :=
    traceCharacter_pole ψ θ ntθ h nh factor root v nv pos cop pole
  let : Normal F L := normal
  let : FiniteDimensional F L := Module.finite_of_finrank_pos (degree.symm ▸ hp.out.pos)
  let : IsGalois F L := {}
  let D : FiniteGaloisIntermediateField F Ω := ⟨L⟩
  have upper := upperGroups_of_lowerGroups w lower
  have full : w.valuationSubring.decompositionSubgroup F = ⊤ := by
    have atZero : upperGroup F w 0 = ⊤ := by simpa using upper 0
    rw [← top_le_iff, ← atZero]
    exact Subgroup.map_subtype_le _
  have baseEq : w.valuationSubring.comap (algebraMap F L) =
      (O.comap (algebraMap L Ω)).comap (algebraMap F L) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, above]
    exact (Valuation.isEquiv_iff_valuationSubring ..).mp overv
  obtain ⟨g,hg⟩ := ValuationSubring.exists_algEquiv_smul_eq_of_comap_eq baseEq
  have fixed : g ∈ w.valuationSubring.decompositionSubgroup F := full ▸ Subgroup.mem_top _
  have place : O.comap (algebraMap L Ω) = w.valuationSubring := hg.symm.trans fixed
  rw [factorχ]
  have eq := coefficientSwan_eq_of_finiteHerbrand O D w place
    (fun t _ {_ _} le ↦ finiteRestriction_map_upper O v nv above t le) _ (characterLine χ)
    (Representation.Equiv.refl _)
  exact eq.trans (quotientUpperSwan_singleBreak w χ nonχ m upper)


section Minimum
variable {B : Type} [Field B] (ν : Valuation B ℤᵐ⁰) (p : ℕ)

/-- The least pole order among the representatives of the local Artin–Schreier class. -/
def reducedPoleOrder (u : B) : ℕ :=
  sInf (Set.range fun b : B ↦ (-ν.ord (u - (b^p-b))).toNat)

theorem reducedPoleOrder_le (u b : B) :
    reducedPoleOrder ν p u ≤ (-ν.ord (u-(b^p-b))).toNat :=
  Nat.sInf_le ⟨b,rfl⟩

theorem reducedPoleOrder_eq_of_regular (u b : B) (reg : u-(b^p-b) ∈ ν.valuationSubring) :
    reducedPoleOrder ν p u = 0 := by
  have h := ν.mem_valuationSubring_iff_ord_nonneg.mp reg
  have bound := reducedPoleOrder_le ν p u b
  omega

theorem reducedPoleOrder_eq_of_pole [Fact p.Prime] [CharP B p] (u b : B)
    (neg : ν.ord (u-(b^p-b)) < 0) (ndvd : ¬(p:ℤ) ∣ ν.ord (u-(b^p-b))) :
    reducedPoleOrder ν p u = (-ν.ord (u-(b^p-b))).toNat := by
  let a := u-(b^p-b)
  apply le_antisymm (reducedPoleOrder_le ν p u b)
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨c,rfl⟩
  have h := TauCeti.ord_sub_pow_sub_self_le_of_ord_neg_of_not_dvd (v := ν) (Fact.out : p.Prime).one_lt neg ndvd (c-b)
  have eq : a-((c-b)^p-(c-b)) = u-(c^p-c) := by rw [sub_pow_char]; dsimp [a]; ring
  change ν.ord (a-((c-b)^p-(c-b))) ≤ ν.ord a at h
  rw [eq] at h
  exact Int.toNat_le_toNat (neg_le_neg h)
end Minimum

variable (u : F)
include nv in
/-- Over the geometric residue field, one achieves the least pole order in the
original rational function field, including when the pole order is divisible by p. -/
theorem exists_reducedPhase [CharP F p] :
    ∃ b : F, u-(b^p-b) ∈ v.valuationSubring ∨
      (v.ord (u-(b^p-b)) < 0 ∧ ¬(p:ℤ) ∣ v.ord (u-(b^p-b))) := by
  have : Nontrivial v.valueGroup := v.toMonoidWithZeroHom.nontrivial_valueGroup_of_surjective nv
  have : IsDiscreteValuationRing v.valuationSubring := v.valuationSubring_isDiscreteValuationRing
  obtain ⟨t,vt⟩ := nv (WithZero.exp (-1))
  have tn : t ≠ 0 := v.ne_zero_iff.mp (vt ▸ WithZero.exp_ne_zero)
  let π : v.valuationSubring := ⟨t,show v t ≤ 1 by simp [vt]⟩
  have ir : Irreducible π := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr
    (v.maximalIdeal_eq_span_of_map_eq_exp_neg_one (π := π) vt)
  obtain ⟨b,br⟩ := IsDiscreteValuationRing.exists_artinSchreier_reduction p ir u
  refine ⟨b,?_⟩
  rcases br with ⟨a,eq⟩ | ⟨n,a,hn,nd,unit,eq⟩
  · left
    rw [eq,add_sub_cancel_left]
    exact a.property
  · right
    have az : (a : F) ≠ 0 := by exact_mod_cast unit.ne_zero
    have ordA := (v.isUnit_iff_ord_eq_zero az).mp unit
    have ordT : v.ord t = 1 := by simp [Valuation.ord_def,vt]
    have ordR : v.ord (u-(b^p-b)) = -(n:ℤ) := by
      rw [eq,add_sub_cancel_left]
      change v.ord (t⁻¹ ^ n * (a:F)) = _
      rw [v.ord_mul (v.ne_zero_iff.mpr (pow_ne_zero _ (inv_ne_zero tn))) (v.ne_zero_iff.mpr az),
        v.ord_pow,v.ord_inv,ordT,ordA]
      ring
    rw [ordR]
    exact ⟨by omega,by rwa [dvd_neg,Int.natCast_dvd_natCast]⟩

include above nv in
/-- Absolute Swan on a prime-field Artin–Schreier character with an arbitrary rational phase,
uniformly at every prolongation of the chosen normalized geometric place. -/
theorem primePhaseSwan_eq_reducedPoleOrder [CharP F p] [Algebra (ZMod p) F] [Algebra (ZMod p) Ω]
    [IsScalarTower (ZMod p) F Ω] (θ : AddChar (ZMod p) S) (nt : θ ≠ 1)
    {z : Ω} (hr : z^Fintype.card (ZMod p)-z = algebraMap F Ω u) :
    coefficientSwan O (characterLine (character θ hr)) = reducedPoleOrder v p u := by
  obtain ⟨b,red⟩ := exists_reducedPhase (p := p) v nv u
  let r := u-(b^p-b)
  have hy : z^p-z = algebraMap F Ω u := by simpa only [ZMod.card] using hr
  have hr' : (z-algebraMap F Ω b)^Fintype.card (ZMod p) - (z-algebraMap F Ω b) = algebraMap F Ω r := by
    have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
    simp only [ZMod.card,sub_pow_char,r,map_sub,map_pow]
    linear_combination hy
  have hr₀ : (z-algebraMap F Ω 0)^Fintype.card (ZMod p) - (z-algebraMap F Ω 0) = algebraMap F Ω u := by simpa using hr
  have e₀ : character θ hr = character θ hr₀ := by unfold character; rw [translation_independent hr hr₀]
  have eq := e₀.trans ((primeCharacter_shift θ hy 0 hr₀).symm.trans (primeCharacter_shift θ hy b hr'))
  rw [eq]
  rcases red with reg | ⟨neg,nd⟩
  · rw [reducedPoleOrder_eq_of_regular v p u b reg,Nat.cast_zero]
    exact rationalCharacterSwan_regular v O above θ hr' reg
  · have e := reducedPoleOrder_eq_of_pole v p u b neg nd
    let m := (-v.ord r).toNat
    have ordR : v.ord r = -(m:ℤ) := by change v.ord r < 0 at neg; dsimp [m]; omega
    change ¬(p:ℤ) ∣ v.ord r at nd
    rw [ordR,dvd_neg,Int.natCast_dvd_natCast] at nd
    rw [e]
    exact rationalCharacterSwan_pole (p := p) v O above nv θ nt hr' (m := m)
      (by change v.ord r < 0 at neg; omega) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr nd) ordR

include above nv in
/-- An arbitrary finite-field additive character uses a single trace multiplier at every
place. The finite-field character, and in particular its original coefficients, are preserved. -/
theorem rationalCharacterSwan_traceParameter (ψ : AddChar k S) {f : F} {z : Ω}
    (root : z^Fintype.card k-z = algebraMap F Ω f) (θ : AddChar (ZMod p) S) (nt : θ ≠ 1)
    (h : k) (factor : ∀ a : k, ψ a = θ (Algebra.trace (ZMod p) k (h*a))) :
    coefficientSwan O (characterLine (character ψ root)) = reducedPoleOrder v p (algebraMap k F h*f) := by
  let : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  let : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  let : Algebra (ZMod p) F := ZMod.algebra _ _
  let : Algebra (ZMod p) Ω := ZMod.algebra _ _
  let a := algebraMap k F h*f
  have hy := traceRoot_equation (p := p) h root
  have hr : (traceRoot p h z-algebraMap F Ω 0)^Fintype.card (ZMod p) - (traceRoot p h z-algebraMap F Ω 0) = algebraMap F Ω a := by simpa [a] using hy
  rw [character_traceRoot_of_factor ψ θ h factor root,primeCharacter_shift θ hy 0 hr]
  exact primePhaseSwan_eq_reducedPoleOrder v O above nv a θ nt hr


end Local

section Common
open FixedSquareEllipticOpen
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {L : E.curveSystem k P} {Q : CurveReduction E L} (D : DescendedCurveCohomology Q)
    (C : CommonConductorCover Q)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "F₀" => RatFunc (Alg k)
local notation "Ω₀" => GenericPoint (Alg k)
variable {M : Type} [AddCommGroup M] [Module (IsLocalRing.ResidueField Q.R) M]
    {σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) M}
    (sub : GenericSubquotient (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ) σ)
variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
variable (ψ : AddChar k (IsLocalRing.ResidueField Q.R)) (θ : AddChar (ZMod p) (IsLocalRing.ResidueField Q.R)) (nt : θ ≠ 1) (h : k)
    (factor : ∀ a : k, ψ a = θ (Algebra.trace (ZMod p) k (h*a))) {f : RatFunc (Alg k)} {z : GenericPoint (Alg k)}
    (root : z^Fintype.card k-z = algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k)) f)
    (e : σ.Equiv (characterLine (character ψ root)))

include D ψ θ nt factor sub root e in
/-- Each finite lower-ramification sum on the prescribed common cover equals the least
pole order at that very puncture, including wild points with initially p-divisible pole order. -/
theorem CommonConductorCover.lowerSum_rationalCharacter (x : P) :
    lowerConductorSum (C.w x) (C.action sub) (C.cutoff x) =
      reducedPoleOrder (parameterPlace x.val) p (algebraMap k (F₀) h*f) := by
  have := coordinatePlaceResidue_closed x.val
  rw [← C.swan_eq_lowerSum D sub x,coefficientSwan_equiv (Q.O x) e]
  exact rationalCharacterSwan_traceParameter (parameterPlace x.val) (Q.O x) (D.above x)
    (parameterPlace_surjective x.val) ψ root θ nt h factor

include θ nt factor root e in
/-- The residual first-rank GOS equation for any rational additive character now has only
its compact-cohomology side left to evaluate. The right side is explicit on the original
finite set of points, with the same coefficient lattice and the same representation. -/
theorem CommonConductorCover.lowerRank_rationalCharacter_iff (A : GenericCurveLocalSystem (Alg k) D.u σ) :
    C.lowerRank D A sub ↔
      (finrank (κ) ((fourierCompactModuleFunctor D.u (κ) 1).obj A.F) : ℝ) =
        (P.card : ℝ)-2 + ∑ x : P, (reducedPoleOrder (parameterPlace x.val) p (algebraMap k (F₀) h*f) : ℝ) := by
  let := Fintype.ofEquiv P D.boundary
  have r : finrank (κ) M = 1 := e.toLinearEquiv.finrank_eq.trans (Module.finrank_self (κ))
  have sum := Fintype.sum_equiv D.boundary
    (fun x ↦ (reducedPoleOrder (parameterPlace x.val) p (algebraMap k (F₀) h*f) : ℝ))
    (fun x ↦ (lowerConductorSum (C.w (D.boundary.symm x)) (C.action sub) (C.cutoff (D.boundary.symm x))).toReal)
    (fun x ↦ by rw [D.boundary.symm_apply_apply,C.lowerSum_rationalCharacter D sub ψ θ nt h factor root e,ENNReal.toReal_natCast])
  unfold CommonConductorCover.lowerRank
  dsimp only
  rw [r,← Nat.card_congr D.boundary,Nat.card_eq_fintype_card,Fintype.card_coe,← sum,Nat.cast_one,one_mul]

end Common
end DimensionGrowth.Fourier
