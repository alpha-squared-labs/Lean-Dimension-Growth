/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleParameterGeometricConstants
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitSeparableConstants
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-! Exact algebraic constants in the geometric parameter field of the
strictly local trait of SGA 7 I, Exp. I, 4.2(ii). -/

@[expose] public noncomputable section
open IsLocalRing IntermediateField DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleNearbyCycles

private theorem rational_power_root (K : Type) [Field K] (k m : ℕ) (hm : m ≠ 0)
    (c : K) (a : FractionRing (MvPolynomial (Fin k) K)) (ha : a^m = algebraMap K _ c) :
    ∃ b : K, b^m = c := by
  let P := MvPolynomial (Fin k) K
  let F := FractionRing P
  have integral : IsIntegral P a := IsIntegral.of_pow (Nat.pos_of_ne_zero hm)
    (ha ▸ (isIntegral_algebraMap (R := K) (A := F) (x := c)).tower_top (A := P))
  obtain ⟨u,rfl⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed P) integral
  have h : u^m = MvPolynomial.C c := (IsFractionRing.injective P F)
    (by rw [map_pow,ha]; exact IsScalarTower.algebraMap_apply K P F c)
  exact ⟨MvPolynomial.eval (0 : Fin k → K) u,by simpa using congrArg (MvPolynomial.eval (0 : Fin k → K)) h⟩

private theorem exact_of_separable_constants (K : Type) [Field K] (k : ℕ) (E : Type) [Field E]
    [Algebra K E] [Algebra (FractionRing (MvPolynomial (Fin k) K)) E]
    [IsScalarTower K (FractionRing (MvPolynomial (Fin k) K)) E]
    [Algebra.IsSeparable (FractionRing (MvPolynomial (Fin k) K)) E]
    (sepConst : ∀ {z : E}, IsSeparable K z → z ∈ Set.range (algebraMap K E)) : IsIntegrallyClosedIn K E := by
  let F := FractionRing (MvPolynomial (Fin k) K)
  refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap K E).injective,?_⟩
  intro z integ
  let M := IntermediateField.adjoin K {z}
  have : FiniteDimensional K M := IntermediateField.adjoin.finiteDimensional integ
  let S := separableClosure K M
  obtain ⟨p,hp⟩ := ExpChar.exists K
  have : ExpChar S p := expChar_of_injective_algebraMap (algebraMap K S).injective p
  have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap K F).injective p
  have : ExpChar E p := expChar_of_injective_algebraMap (algebraMap K E).injective p
  let t : M := ⟨z,mem_adjoin_simple_self K z⟩
  obtain ⟨n,s,hs⟩ := IsPurelyInseparable.pow_mem S p t
  have sep : IsSeparable K (M.val (s : M)) :=
    (mem_separableClosure_iff.mp s.property).map M.val Subtype.val_injective
  obtain ⟨c,hc⟩ := sepConst sep
  have power : algebraMap K E c = z^(p^n) := hc.trans (congrArg M.val hs)
  have adj : F⟮z⟯ = ⊥ := by
    rw [adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable' F E z p n,← power]
    exact adjoin_simple_eq_bot_iff.mpr ⟨algebraMap K F c,(IsScalarTower.algebraMap_apply K F E c).symm⟩
  obtain ⟨a,ha⟩ := adjoin_simple_eq_bot_iff.mp adj
  change algebraMap F E a = z at ha
  have powA : a^(p^n) = algebraMap K F c := (algebraMap F E).injective (by
    rw [map_pow,ha,← IsScalarTower.algebraMap_apply,power])
  obtain ⟨b,hb⟩ := rational_power_root K k _ (pow_ne_zero _ (expChar_pos K p).ne') c a powA
  refine ⟨b,iterateFrobenius_inj E p n ?_⟩
  change (algebraMap K E b)^(p^n) = z^(p^n)
  rw [← map_pow,hb,power]


variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [IsSepClosed (ResidueField R)] (k : ℕ)
local notation "G" => geometricParameterRing R k
local notation "K" => FractionRing R
local notation "F" => FractionRing (MvPolynomial (Fin k) K)
local notation "E" => FractionRing G
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Over a strictly henselian trait, every element of the geometric
parameter field algebraic over the original fraction field is constant. -/
theorem geometricParameter_exactConstants : IsIntegrallyClosedIn K E := by
  let f := (parameterPolynomialGerm R k).comp (MvPolynomial.C (σ := Fin k))
  let : Algebra R G := f.toAlgebra
  have : IsScalarTower R G E := inferInstance
  have : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq (R := R) (S := K) (A := E) fun r ↦ (parameterGeneric_constant R k r).symm
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq' (R := K) (S := F) (A := E) rfl
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨_,_,irr⟩ := geometricParameter_uniformizer R k hπ
  let D := ResidueField (parameterLocalRing R k)
  let L := FractionRing (MvPolynomial (Fin k) (ResidueField R))
  let Ω := SeparableClosure D
  let e := (parameterResidueEquiv R k).symm
  let : Algebra L D := e.toRingHom.toAlgebra
  let : Algebra L Ω := ((algebraMap D Ω).comp e.toRingHom).toAlgebra
  let : Algebra (ResidueField R) Ω := ((algebraMap L Ω).comp (algebraMap (ResidueField R) L)).toAlgebra
  have : IsScalarTower L D Ω := IsScalarTower.of_algebraMap_eq' (R := L) (S := D) (A := Ω) rfl
  have : IsScalarTower (ResidueField R) L Ω := IsScalarTower.of_algebraMap_eq' (R := ResidueField R) (S := L) (A := Ω) rfl
  have : Algebra.IsSeparable L D := ⟨fun x ↦ by
    obtain ⟨a,rfl⟩ := e.surjective x
    exact isSeparable_algebraMap a⟩
  have : Algebra.IsSeparable L Ω := Algebra.IsSeparable.trans L D Ω
  have : IsIntegrallyClosedIn (ResidueField R) Ω := exact_of_separable_constants (ResidueField R) k Ω (fun {z} hz ↦
    minpoly.mem_range_of_degree_eq_one _ _ (IsSepClosed.degree_eq_one_of_irreducible _
      (minpoly.irreducible hz.isIntegral) hz))
  let ev := geometricGermEvaluation (parameterGeometricPoint R k)
  have value (r : R) : ev (algebraMap R G r) = algebraMap (ResidueField R) Ω (residue R r) := by
    change ev (affineCoordinateGerm (specialGenericPrime R k) (MvPolynomial.C r)) = _
    rw [show ev = geometricGermEvaluation (affineResidueGeometricPoint (specialGenericPrime R k)) from rfl,
      affineCoordinateGerm_evaluation]
    apply congrArg (algebraMap D Ω)
    apply (parameterResidueEquiv R k).injective
    change parameterResidueEquiv R k _ = parameterResidueEquiv R k (e _)
    rw [parameterResidueEquiv_polynomial,MvPolynomial.map_C,RingEquiv.apply_symm_apply]
    exact (IsScalarTower.algebraMap_apply (ResidueField R) (MvPolynomial (Fin k) (ResidueField R)) L _).symm
  exact exact_of_separable_constants K k E (fun hz ↦
    strictTrait_separableConstants ev value hπ (show Irreducible (algebraMap R G π) from irr) hz)

end DimensionGrowth.EtaleNearbyCycles
