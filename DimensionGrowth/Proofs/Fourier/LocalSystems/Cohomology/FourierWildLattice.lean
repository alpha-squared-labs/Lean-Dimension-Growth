/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierSwanReduction
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzValuationWild
import all DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticTwistedWildStalk
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzTameInertia
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.ZMod.LocalRing

/-! Positive upper ramification at a discrete geometric place and the finite
inertia quotients used in the reduction of the curve conductor. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical WithZero MatrixGroups
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity TauCeti.IsLocalRing

/-- Every open normal quotient of the positive upper group at a geometric
discrete place in equal characteristic p is a p-group. -/
theorem upperAt_proP {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
    {p : ℕ} [Fact p.Prime] [CharP F p] (v : Valuation F ℤᵐ⁰) (nv : Function.Surjective v)
    (O : ValuationSubring Ω) (above : O.comap (algebraMap F Ω) = v.valuationSubring)
    {t : ℝ} (pos : 0 < t) (U : OpenNormalSubgroup (upperAt F O t)) :
    IsPGroup p (upperAt F O t ⧸ U.toSubgroup) := by
  apply Katz.proP_of_finite_restrictions
  intro D
  let P := O.comap (algebraMap D Ω)
  obtain ⟨w,nw,place⟩ := normalizeAt v nv P (levelAbove O D v above)
  have : CharP D p := charP_of_injective_algebraMap (algebraMap F D).injective p
  apply (lowerOne_isPGroup (F := F) (p := p) w nw).to_le
  apply Subgroup.map_le_iff_le_comap.mpr
  intro g hg
  have atD := Subgroup.mem_iInf.mp hg D
  change AlgEquiv.restrictNormalHom D.toIntermediateField g ∈
    (upperRamificationGroup (P.decompositionSubgroup F) P t).map (P.decompositionSubgroup F).subtype at atD
  rw [← place] at atD
  exact Subgroup.map_mono (by simpa only [ramificationGroup_def,show ((1:ℤ)+1).toNat = 1+1 by decide] using
    upperRamificationGroup_le_ramificationGroup_one (w.valuationSubring.decompositionSubgroup F) w.valuationSubring pos) atD

/-- A finite continuous image of positive inertia has order invertible
in any local coefficient ring of residue characteristic two. -/
theorem inertiaQuotient_of_openKernel {R G V : Type} [CommRing R] [IsLocalRing R]
    [CharP (IsLocalRing.ResidueField R) 2] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (I : Subgroup G) {p : ℕ} [hp : Fact p.Prime] (odd : p ≠ 2)
    (wild : ∀ U : OpenNormalSubgroup I, IsPGroup p (I ⧸ U.toSubgroup))
    {H : Type} [Group H] [Finite H] (π : I →* H) (openKer : IsOpen (π.ker : Set I))
    (τ : Representation R H V) (action : ∀ g : I, ρ g = τ (π g)) : Nonempty (InertiaQuotient ρ I) := by
  let U : OpenNormalSubgroup I := ⟨⟨π.ker,openKer⟩,inferInstance⟩
  have group : IsPGroup p π.range := (wild U).of_equiv (QuotientGroup.quotientKerEquivRange π)
  let : Fintype π.range := Fintype.ofFinite _
  obtain ⟨m,card⟩ := group.exists_card_eq
  have nz : (p : IsLocalRing.ResidueField R) ≠ 0 := by
    apply mt ((CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) 2 p).mp)
    exact Nat.prime_two.coprime_iff_not_dvd.mp ((Nat.coprime_primes Nat.prime_two hp.out).2 (Ne.symm odd))
  have unit : IsUnit (Fintype.card π.range : R) := by
    apply isUnit_of_map_unit (IsLocalRing.residue R)
    rw [map_natCast,← Nat.card_eq_fintype_card,card,Nat.cast_pow]
    exact (isUnit_iff_ne_zero.mpr nz).pow _
  let := unit.invertible
  exact ⟨{ H := π.range, π := π.rangeRestrict, onto := π.rangeRestrict_surjective,
           action := τ.comp π.range.subtype, factors := action }⟩

private theorem binaryCongruenceKernel {d n : ℕ}
    (f : ZMod (2^(n+1)) →+* ZMod 2) [IsLocalHom f] (surj : Function.Surjective f)
    (size : Nat.card (RingHom.ker f) = 2^n) :
    Nat.card (GeneralLinearGroup.map (n := Fin d) f).ker = (2^n)^(d*d) := by
  let h := GeneralLinearGroup.map (n := Fin d) f
  have onto : Function.Surjective h := by
    intro g
    let A : Matrix (Fin d) (Fin d) (ZMod (2^(n+1))) := Matrix.of fun i j ↦ (surj (g.val i j)).choose
    have eq : f.mapMatrix A = g.val := Matrix.ext fun i j ↦ (surj (g.val i j)).choose_spec
    have u : IsUnit A := isUnit_of_map_unit f.mapMatrix A (eq ▸ g.isUnit)
    exact ⟨u.unit,Units.ext ((congrArg f.mapMatrix u.unit_spec).trans eq)⟩
  have card := Subgroup.card_ker_mul_card_of_surjective (f := h) onto
  rw [Matrix.natCard_GL_eq_natCard_ker_pow_mul (n := Fin d) f surj, size, Fintype.card_fin] at card
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos card

/-- The reduction modulo two of a continuous integral matrix representation
of a pro-p group, p odd, detects its full image, without a rank bound. -/
theorem binaryWildKernel {Γ : Type} [Group Γ] [TopologicalSpace Γ] {p d : ℕ}
    [hp : Fact p.Prime] (odd : p ≠ 2)
    (wild : ∀ U : OpenNormalSubgroup Γ, IsPGroup p (Γ ⧸ U.toSubgroup))
    (ρ : Γ →* GL (Fin d) ℤ_[2]) (cont : Continuous ρ) :
    ((GeneralLinearGroup.map (n := Fin d) (PadicInt.toZModPow (p := 2) 1)).comp ρ).ker ≤ ρ.ker := by
  intro g hg
  change ρ g = 1
  have lev (n : ℕ) : GeneralLinearGroup.map (PadicInt.toZModPow (p := 2) (n+1)) (ρ g) = 1 := by
    let r := GeneralLinearGroup.map (n := Fin d) (PadicInt.toZModPow (p := 2) (n+1))
    let φ := r.comp ρ
    have continuous : Continuous r := Continuous.units_map _
      (continuous_id.matrix_map (Katz.reduction_continuous _))
    have openKer : IsOpen (φ.ker : Set Γ) :=
      (isOpen_discrete ({1} : Set (GL (Fin d) (ZMod (2^(n+1)))))).preimage (continuous.comp cont)
    let U : OpenNormalSubgroup Γ := ⟨⟨φ.ker,openKer⟩,inferInstance⟩
    have pg : IsPGroup p φ.range := (wild U).of_equiv (QuotientGroup.quotientKerEquivRange φ)
    let f := ZMod.castHom (pow_dvd_pow 2 (show 1 ≤ n+1 by omega)) (ZMod (2^1))
    have : IsLocalHom f := ZMod.isLocalHom_castHom_pow (Nat.succ_ne_zero n)
    have card := binaryCongruenceKernel (d := d) f (ZMod.castHom_surjective _)
      (ZMod.natCard_ker_castHom 2 (pow_succ 2 n).symm (by decide))
    let h := GeneralLinearGroup.map (n := Fin d) f
    have mem : φ g ∈ h.ker := by
      change GeneralLinearGroup.map f (GeneralLinearGroup.map _ (ρ g)) = 1
      rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
        show f.comp (PadicInt.toZModPow (p := 2) (n+1)) = PadicInt.toZModPow 1 from
          PadicInt.zmod_cast_comp_toZModPow 1 (n+1) (by omega)]
      exact hg
    let y : h.ker := ⟨φ g,mem⟩
    obtain ⟨m,hm⟩ := pg ⟨φ g,g,rfl⟩
    have pow_y : y^p^m = 1 := Subtype.ext (congrArg (fun v : φ.range ↦ v.val) hm)
    have a : orderOf y ∣ p^m := orderOf_dvd_of_pow_eq_one pow_y
    have b := orderOf_dvd_natCard y
    rw [card] at b
    have cp := ((Nat.coprime_primes hp.out Nat.prime_two).2 odd).pow_left m
    exact congrArg Subtype.val (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes ((cp.pow_right n).pow_right _) a b))
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  cases n with
  | zero =>
    have : Subsingleton (ZMod (2 ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ n =>
    exact (congrArg (fun u : GL (Fin d) (ZMod (2^(n+1))) ↦ u.val i j) (lev n)).trans
      (congrArg (fun u : GL (Fin d) (ZMod (2^(n+1))) ↦ u.val i j)
        (map_one (GeneralLinearGroup.map (n := Fin d) (PadicInt.toZModPow (p := 2) (n+1)))).symm)

/-- Restrict the integral representation to the underlying 2-adic lattice. -/
def restrictBinary {R G V : Type} [CommRing R] [Algebra ℤ_[2] R] [Group G] [AddCommGroup V]
    [Module R V] [Module ℤ_[2] V] [IsScalarTower ℤ_[2] R V] (ρ : Representation R G V) :
    Representation ℤ_[2] G V where
  toFun g := (ρ g).restrictScalars ℤ_[2]
  map_one' := by ext x; change ρ 1 x = x; rw [map_one]; rfl
  map_mul' g h := by ext x; change ρ (g*h) x = ρ g (ρ h x); rw [map_mul]; rfl

/-- Matrices of the restricted action in a finite 2-adic basis. -/
def latticeMatrices {R G V : Type} [CommRing R] [Algebra ℤ_[2] R] [Group G] [AddCommGroup V]
    [Module R V] [Module ℤ_[2] V] [IsScalarTower ℤ_[2] R V] {d : ℕ}
    (b : Basis (Fin d) ℤ_[2] V) (ρ : Representation R G V) : G →* GL (Fin d) ℤ_[2] :=
  ((LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp (restrictBinary ρ)).toHomUnits

/-- The action of a pro-p subgroup on a finite free 2-adic lattice
factors through a finite group of odd order for every odd prime p. -/
theorem inertiaQuotient_of_binaryLattice {R G V : Type} [CommRing R] [IsLocalRing R] [Algebra ℤ_[2] R]
    [CharP (IsLocalRing.ResidueField R) 2] [Group G] [TopologicalSpace G] [AddCommGroup V]
    [Module R V] [Module ℤ_[2] V] [IsScalarTower ℤ_[2] R V] {d p : ℕ} [Fact p.Prime] (odd : p ≠ 2) (b : Basis (Fin d) ℤ_[2] V)
    (ρ : Representation R G V) (cont : Continuous (latticeMatrices b ρ)) (I : Subgroup G)
    (wild : ∀ U : OpenNormalSubgroup I, IsPGroup p (I ⧸ U.toSubgroup)) : Nonempty (InertiaQuotient ρ I) := by
  let M := (latticeMatrices b ρ).comp I.subtype
  let f := GeneralLinearGroup.map (n := Fin d) (PadicInt.toZModPow (p := 2) 1)
  let red := f.comp M
  have cm : Continuous M := cont.comp continuous_subtypeVal
  have cf : Continuous f := Continuous.units_map _ (continuous_id.matrix_map (Katz.reduction_continuous _))
  have openKer : IsOpen (red.ker : Set I) := (isOpen_discrete ({1} : Set (GL (Fin d) (ZMod (2^1))))).preimage (cf.comp cm)
  have detection : red.ker ≤ (ρ.comp I.subtype).ker := by
    intro g h
    have eq : M g = 1 := binaryWildKernel odd wild M cm h
    have id : (restrictBinary ρ) g.val = 1 := (LinearMap.toMatrixAlgEquiv b).injective
      ((congrArg Units.val eq).trans (map_one (LinearMap.toMatrixAlgEquiv b)).symm)
    exact LinearMap.ext (fun x ↦ LinearMap.congr_fun id x)
  let e := QuotientGroup.quotientKerEquivRange red
  let ψ := (QuotientGroup.lift red.ker (ρ.comp I.subtype) detection).comp e.symm.toMonoidHom
  apply inertiaQuotient_of_openKernel ρ I odd wild red.rangeRestrict _ ψ
  · intro g
    change ρ g = QuotientGroup.lift red.ker _ detection (e.symm (red.rangeRestrict g))
    rw [← show e (QuotientGroup.mk g) = red.rangeRestrict g from rfl,e.symm_apply_apply]
    rfl
  · simpa only [MonoidHom.ker_rangeRestrict] using openKer

/-- Simultaneous positive inertia quotients at the discrete places of a
curve, in the form required by the curve comparison of the shared realization. -/
theorem curveWildQuotients {K R V I : Type} [Field K] {p d : ℕ} [Fact p.Prime] [CharP K p]
    (odd : p ≠ 2) [CommRing R] [IsLocalRing R] [Algebra ℤ_[2] R] [CharP (IsLocalRing.ResidueField R) 2]
    [AddCommGroup V] [Module R V] [Module ℤ_[2] V] [IsScalarTower ℤ_[2] R V]
    (b : Basis (Fin d) ℤ_[2] V) (ρ : Representation R (GeometricGroup K) V)
    (cont : Continuous (latticeMatrices b ρ)) (v : I → Valuation (RatFunc K) ℤᵐ⁰)
    (normalized : ∀ i, Function.Surjective (v i)) (O : I → ValuationSubring (GenericPoint K))
    (above : ∀ i, (O i).comap (algebraMap (RatFunc K) (GenericPoint K)) = (v i).valuationSubring) :
    ∀ i t, 0 < t → Nonempty (InertiaQuotient ρ (upperAt (RatFunc K) (O i) t)) :=
  fun i _ ht ↦ inertiaQuotient_of_binaryLattice odd b ρ cont _
    (upperAt_proP (v i) (normalized i) (O i) (above i) ht)

open MeasureTheory in
open scoped ENNReal in
/-- Reduction of the Swan conductor of a continuous binary lattice at a
discrete geometric place, in every odd characteristic and in every rank. -/
theorem upperSwan_binaryLattice {K R V : Type} [Field K] {p d : ℕ} [Fact p.Prime] [CharP K p]
    (odd : p ≠ 2) [CommRing R] [IsLocalRing R] [Algebra ℤ_[2] R] [CharP (IsLocalRing.ResidueField R) 2]
    [Algebra R Coeff] [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [Module ℤ_[2] V] [IsScalarTower ℤ_[2] R V] (b : Basis (Fin d) ℤ_[2] V)
    (ρ : Representation R (GeometricGroup K) V) (cont : Continuous (latticeMatrices b ρ))
    (v : Valuation (RatFunc K) ℤᵐ⁰) (nv : Function.Surjective v) (O : ValuationSubring (GenericPoint K))
    (above : O.comap (algebraMap (RatFunc K) (GenericPoint K)) = v.valuationSubring) :
    upperSwan O (extendLattice Coeff ρ) =
      ∫⁻ t : ℝ, (Set.Ioi (0:ℝ)).indicator (fun u ↦
        (inertiaFixedCodim (extendLattice (IsLocalRing.ResidueField R) ρ) (upperAt (RatFunc K) O u) : ℝ≥0∞)) t := by
  apply upperSwan_reduction
  intro t ht
  exact inertiaQuotient_of_binaryLattice odd b ρ cont _ (upperAt_proP v nv O above ht)

end DimensionGrowth.Fourier
