/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveNormalizationStalks
public import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! Dimensions for the projection in SGA 7 I, Exposé I, 4.2(ii).
The projection on a component may have positive relative dimension.
After passing to the function field of the chosen coordinates this
dimension is computed on the actual localization. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory DimensionGrowth.EtaleCompactSections
open scoped TensorProduct
namespace DimensionGrowth.EtaleNearbyCycles

/-- A quasi-finite projection of affine n-space to affine d-space
requires n ≤ d, already on the generic fibre of the trait. -/
theorem affineProjection_dimension_le (K : Type) [Field K] (n d : ℕ)
    (g : Spec (.of (MvPolynomial (Fin n) K)) ⟶ Spec (.of (MvPolynomial (Fin d) K)))
    [LocallyQuasiFinite g] : n ≤ d := by
  have h := quasiFinite_dimension_le g
  change topologicalKrullDim (PrimeSpectrum _) ≤ topologicalKrullDim (PrimeSpectrum _) at h
  simpa only [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin, Nat.cast_le] using h

/-- The obstruction to a quasi-finite projection persists on every
nonempty principal open D(b) of affine space. Such opens form a basis. -/
theorem principalOpenProjection_dimension_le (K : Type) [Field K] (n k : ℕ)
    (b : MvPolynomial (Fin n) K) (nonzero : b ≠ 0)
    (g : Spec (.of (Localization.Away b)) ⟶ Spec (.of (MvPolynomial (Fin k) K)))
    [LocallyQuasiFinite g] : n ≤ k := by
  let P := MvPolynomial (Fin n) K
  let A := Localization.Away b
  have : Algebra.FiniteType K A := inferInstanceAs (Algebra.FiniteType K (Localization.Away b))
  let i := IsScalarTower.toAlgHom K P A
  have injective : Function.Injective i :=
    IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors nonzero)
  have lower := independent_coordinates_le_dimension
    ((i.algebraicIndependent_iff injective).mpr (MvPolynomial.algebraicIndependent_X (Fin n) K))
  have upper := quasiFinite_dimension_le g
  change topologicalKrullDim (PrimeSpectrum A) ≤ topologicalKrullDim (PrimeSpectrum _) at upper
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin] at upper
  exact_mod_cast lower.trans upper

/-- Functions lifting algebraically independent residues are independent
over the DVR. Any relation can be divided repeatedly by the uniformizer
because its image acts injectively, forcing every coefficient to vanish. -/
theorem independent_of_residue (R A L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing A] [Algebra R A] [Module.IsTorsionFree R A]
    [CommRing L] [Algebra (IsLocalRing.ResidueField R) L]
    (ρ : A →+* L) (over : ρ.comp (algebraMap R A) =
      (algebraMap (IsLocalRing.ResidueField R) L).comp (IsLocalRing.residue R))
    {ι : Type} (x : ι → A) (ind : AlgebraicIndependent (IsLocalRing.ResidueField R) (ρ ∘ x)) :
    AlgebraicIndependent R x := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have divide (P : MvPolynomial ι R) (zero : MvPolynomial.aeval x P = 0) : MvPolynomial.C π ∣ P := by
    apply (MvPolynomial.C_dvd_iff_map_hom_eq_zero (IsLocalRing.residue R) π (fun c ↦ by
      rw [IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq,Ideal.mem_span_singleton]) P).mpr
    apply (algebraicIndependent_iff.mp ind)
    have eq := MvPolynomial.map_aeval_eq_aeval_map (IsLocalRing.residue R) ρ over.symm P x
    exact eq.symm.trans ((congrArg ρ zero).trans (map_zero ρ))
  have allPow (n : ℕ) (P : MvPolynomial ι R) (zero : MvPolynomial.aeval x P = 0) :
      MvPolynomial.C (π^n) ∣ P := by
    induction n generalizing P with
    | zero => simp
    | succ n ih =>
      obtain ⟨Q,rfl⟩ := divide P zero
      rw [map_mul,MvPolynomial.aeval_C,← Algebra.smul_def] at zero
      obtain ⟨T,hT⟩ := ih Q ((smul_eq_zero_iff_right hπ.ne_zero).mp zero)
      exact ⟨T,by rw [hT,pow_succ',map_mul,mul_assoc]⟩
  apply algebraicIndependent_iff.mpr
  intro P hP
  ext d
  have mem : P.coeff d ∈ ⨅ n : ℕ, (IsLocalRing.maximalIdeal R)^n := by
    apply (Submodule.mem_iInf _).mpr
    intro n
    rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact (MvPolynomial.C_dvd_iff_dvd_coeff _ _).mp (allPow n P hP) d
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top',Ideal.mem_bot] at mem
  simpa using mem

/-- Noether normalization of the special-fibre point closure chooses
the k coordinates. A surjection to its affine coordinate ring lifts all
coordinates to the original affine family, where they stay independent. -/
theorem exists_special_projection (R A B : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing A] [Algebra R A] [Module.IsTorsionFree R A]
    [CommRing B] [IsDomain B] [Algebra (IsLocalRing.ResidueField R) B]
    [Algebra.FiniteType (IsLocalRing.ResidueField R) B]
    (ρ : A →+* B) (surj : Function.Surjective ρ) (over : ρ.comp (algebraMap R A) =
      (algebraMap (IsLocalRing.ResidueField R) B).comp (IsLocalRing.residue R)) :
    ∃ (k : ℕ) (x : Fin k → A), ringKrullDim B = k ∧
      (MvPolynomial.aeval (R:=IsLocalRing.ResidueField R) (ρ ∘ x)).Finite ∧
      AlgebraicIndependent (IsLocalRing.ResidueField R) (ρ ∘ x) ∧ AlgebraicIndependent R x := by
  let κ := IsLocalRing.ResidueField R
  obtain ⟨k,g,inj,fin⟩ := exists_finite_inj_algHom_of_fg κ B
  choose x hx using fun j : Fin k ↦ surj (g (MvPolynomial.X j))
  have eq : ρ ∘ x = g ∘ MvPolynomial.X := funext hx
  have eval : MvPolynomial.aeval (ρ ∘ x) = g := eq ▸ (MvPolynomial.aeval_unique g).symm
  have ind : AlgebraicIndependent κ (ρ ∘ x) := algebraicIndependent_iff_injective_aeval.mpr (eval ▸ inj)
  have dim : ringKrullDim B = k := by
    algebraize [g.toRingHom]
    have : FaithfulSMul (MvPolynomial (Fin k) κ) B :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
    have : Module.Finite (MvPolynomial (Fin k) κ) B := fin
    have : Algebra.IsIntegral (MvPolynomial (Fin k) κ) B := inferInstance
    simpa [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]
      using dimension_eq_of_integral_extension (R:=MvPolynomial (Fin k) κ) (A:=B)
  exact ⟨k,x,dim,eval ▸ fin,ind,independent_of_residue R A B ρ over x ind⟩

/-- The lifted coordinates also give a dominant projection after passing
to the generic fibre, since the fraction field of a DVR is algebraic
over it and localization injects the torsion-free coordinate algebra. -/
theorem independent_generic_coordinates (R A K T : Type) [CommRing R] [IsDomain R]
    [CommRing A] [Algebra R A] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing T] [Algebra R T] [Algebra K T] [IsScalarTower R K T]
    (i : A →ₐ[R] T) (inj : Function.Injective i) {k : ℕ} (x : Fin k → A)
    (ind : AlgebraicIndependent R x) : AlgebraicIndependent K (i ∘ x) := by
  have : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic K (nonZeroDivisors R)
  exact ((i.algebraicIndependent_iff inj).mpr ind).extendScalars K

open Algebra Cardinal
/-- The coordinate algebra S of the generic fibre of a dominant affine
projection is obtained by inverting the nonzero elements of P in A.
Its dimension over Frac(P) is the total dimension less dim P. -/
theorem projection_generic_dimension (K P A E S : Type) [Field K] [CommRing P] [IsDomain P]
    [CommRing A] [IsDomain A] [Field E] [CommRing S]
    [Algebra K P] [Algebra K A] [Algebra P A] [FaithfulSMul P A]
    [Algebra P E] [IsFractionRing P E] [Algebra K E] [IsScalarTower K P E]
    [Algebra A S] [Algebra E S] [Algebra K S] [IsScalarTower K A S] [IsScalarTower K E S]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors P)) S]
    [Algebra.FiniteType K P] [Algebra.FiniteType K A] [Algebra.FiniteType E S] :
    ringKrullDim A = ringKrullDim P + ringKrullDim S := by
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors P)
  have good : M ≤ nonZeroDivisors A := by
    rintro _ ⟨p,hp,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr ((map_ne_zero_iff (algebraMap P A)
      (FaithfulSMul.algebraMap_injective P A)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hp))
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S good
  have : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsLocalization.injective S good)
  have : Algebra.IsAlgebraic A S := IsLocalization.isAlgebraic S M
  have pa : Algebra.trdeg K A = Algebra.trdeg K S := by
    simpa only [trdeg_eq_zero (R:=A) (A:=S),add_zero] using trdeg_add_eq (A:=S) K A
  have : Algebra.IsAlgebraic P E := IsLocalization.isAlgebraic E (nonZeroDivisors P)
  have pe : Algebra.trdeg K P = Algebra.trdeg K E := by
    simpa only [trdeg_eq_zero (R:=P) (A:=E),add_zero] using trdeg_add_eq (A:=E) K P
  have eq := trdeg_add_eq (A:=S) K E
  rw [← pe,← pa] at eq
  have sum := congrArg Cardinal.toNat eq
  rw [Cardinal.toNat_add trdeg_lt_aleph0_of_finiteType trdeg_lt_aleph0_of_finiteType] at sum
  rw [finiteType_dimension_eq_trdeg (k:=K) (A:=A),finiteType_dimension_eq_trdeg (k:=K) (A:=P),
    finiteType_dimension_eq_trdeg (k:=E) (A:=S), ← Nat.cast_add,sum]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- For an integral affine variety dominating parameter space, the
coordinate ring of the scheme-theoretic generic fibre is the tensor
product with the function field of the parameter space. -/
theorem projection_tensor_dimension (K P A : Type) [Field K] [CommRing P] [IsDomain P]
    [CommRing A] [IsDomain A] [Algebra K P] [Algebra P A] [Algebra K A]
    [IsScalarTower K P A] [FaithfulSMul P A] [Algebra.FiniteType K P] [Algebra.FiniteType K A] :
    ringKrullDim A = ringKrullDim P + ringKrullDim ((FractionRing P) ⊗[P] A) := by
  have : Algebra.FiniteType P A := Algebra.FiniteType.of_restrictScalars_finiteType K P A
  let S := FractionRing P ⊗[P] A
  have : IsScalarTower K A S := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply K P A, IsScalarTower.algebraMap_apply K P S,
      IsScalarTower.algebraMap_apply P A S]
  exact projection_generic_dimension K P A (FractionRing P) S

/-- Over k independent coordinates the geometric generic fibre has
codimension k in the total dimension, including after an algebraic
extension of the function field of the parameter space. -/
theorem projection_geometric_dimension (K : Type) [Field K] (k : ℕ) (A : Type) [CommRing A]
    [IsDomain A] [Algebra K A] [Algebra (MvPolynomial (Fin k) K) A]
    [IsScalarTower K (MvPolynomial (Fin k) K) A] [FaithfulSMul (MvPolynomial (Fin k) K) A]
    [Algebra.FiniteType K A] (L : Type) [Field L]
    [Algebra (FractionRing (MvPolynomial (Fin k) K)) L]
    [Algebra.IsAlgebraic (FractionRing (MvPolynomial (Fin k) K)) L] :
    let P := MvPolynomial (Fin k) K
    let E := FractionRing P
    ringKrullDim A = k + ringKrullDim ((E ⊗[P] A) ⊗[E] L) := by
  let P := MvPolynomial (Fin k) K
  let E := FractionRing P
  let B := E ⊗[P] A
  have : Module.Free E B := Module.Free.of_divisionRing E B
  have : Module.Flat E B := Module.Flat.of_free
  have : FaithfulSMul B (B ⊗[E] L) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (Algebra.TensorProduct.includeLeft_injective (S:=E) (A:=B) (algebraMap E L).injective)
  have : Algebra.IsIntegral E L := Algebra.IsAlgebraic.isIntegral
  change ringKrullDim A = k + ringKrullDim (B ⊗[E] L)
  rw [dimension_eq_of_integral_extension (R:=B) (A:=B ⊗[E] L), projection_tensor_dimension K P A]
  simp [P, B, E, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]

end DimensionGrowth.EtaleNearbyCycles
