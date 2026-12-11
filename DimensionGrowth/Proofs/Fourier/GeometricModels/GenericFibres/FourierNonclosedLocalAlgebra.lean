/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSubalgebraLimit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SeparablyClosed
public import StacksFrontier.RingTheory.LocalRing.ResidueFieldTranscendence
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.NormalLocalExactSequence

/-! A strict local ring of transcendence degree at most two with nonclosed
centre contains a separably closed coefficient field over which its polynomial
line has transcendence degree at most two. -/
@[expose] public noncomputable section
open AlgebraicGeometry Polynomial IsLocalRing
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- The residue field at the centre contains the affine coordinate domain of its closure. -/
theorem fourierPoint_residueTranscendence {k A O : Type} [Field k] [CommRing A] [Algebra k A]
    [CommRing O] [IsLocalRing O] [Algebra k O] (φ : A →ₐ[k] O)
    (x : PrimeSpectrum A) (centre : (maximalIdeal O).comap φ.toRingHom = x.asIdeal)
    : Algebra.trdeg k (A ⧸ x.asIdeal) ≤ Algebra.trdeg k (ResidueField O) := by
  let ρ := (IsScalarTower.toAlgHom k O (ResidueField O)).comp φ
  have ker : ∀ y, y ∈ x.asIdeal ↔ ρ y = 0 := fun y ↦ by
    rw [← centre]
    exact (residue_eq_zero_iff _).symm
  let i := Ideal.Quotient.liftₐ x.asIdeal ρ (fun y h ↦ (ker y).mp h)
  have inj : Function.Injective i := RingHom.lift_injective_of_ker_le_ideal x.asIdeal
    (f := (residue O).comp φ.toRingHom) (fun y h ↦ (ker y).mp h) (fun y h ↦ (ker y).mpr h)
  exact trdeg_le_of_injective i inj

/-- A nonclosed point has a transcendental affine coordinate over the ground field. -/
theorem fourierNonclosed_quotientTranscendence {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (x : PrimeSpectrum A) (nonclosed : ¬ IsClosed ({x} : Set (PrimeSpectrum A))) :
    1 ≤ Algebra.trdeg k (A ⧸ x.asIdeal) := by
  apply Cardinal.one_le_iff_ne_zero.mpr
  intro zero
  have : Algebra.IsAlgebraic k (A ⧸ x.asIdeal) := trdeg_eq_zero_iff.mp zero
  exact nonclosed ((PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr
    (Ideal.Quotient.maximal_of_isField _ (isField_of_isIntegral_of_isField' (Field.toIsField k))))

/-- At a nonclosed centre, the image of an affine coordinate ring in the
residue field has positive transcendence degree. -/
theorem fourierNonclosed_residueTranscendence {k A O : Type} [Field k] [CommRing A] [Algebra k A]
    [CommRing O] [IsLocalRing O] [Algebra k O] (φ : A →ₐ[k] O)
    (x : PrimeSpectrum A) (centre : (maximalIdeal O).comap φ.toRingHom = x.asIdeal)
    (nonclosed : ¬ IsClosed ({x} : Set (PrimeSpectrum A))) : 1 ≤ Algebra.trdeg k (ResidueField O) :=
  (fourierNonclosed_quotientTranscendence x nonclosed).trans (fourierPoint_residueTranscendence φ x centre)

/-- A finite-type affine point either has closure of dimension at most r,
or its coordinate domain has at least r+1 algebraically independent parameters. -/
theorem fourierPoint_dimensionOrTrdeg (k A : Type) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (x : PrimeSpectrum A) (r : ℕ) :
    topologicalKrullDim (closure ({x} : Set (PrimeSpectrum A))) ≤ r ∨
      ↑(r+1 : ℕ) ≤ Algebra.trdeg k (A ⧸ x.asIdeal) := by
  obtain ⟨n,φ,dim,inj,_⟩ := noether_normalization_global (k := k) (T := A ⧸ x.asIdeal)
  by_cases small : n ≤ r
  · left
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk x.asIdeal))
    have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    have im : Set.range i = closure ({x} : Set (Spec (.of A))) := by
      change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk x.asIdeal)) = closure ({x} : Set (PrimeSpectrum A))
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker,PrimeSpectrum.closure_singleton]
    rw [← im, ← i.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq]
    change topologicalKrullDim (PrimeSpectrum (A ⧸ x.asIdeal)) ≤ r
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← dim]
    exact_mod_cast small
  · right
    have le := lift_trdeg_le_of_injective φ inj
    simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_id] at le
    exact (Nat.cast_le.mpr (show r+1 ≤ n by omega)).trans le

/-- If the residue field supplies t independent parameters and the strict
local ring has transcendence degree at most b+t, its polynomial line has
transcendence degree at most b+1 over a separably closed coefficient field. -/
theorem fourierPoint_polynomialCoefficientField (k O : Type) [Field k] [CommRing O] [IsDomain O]
    [HenselianLocalRing O] [IsSepClosed (ResidueField O)] [Algebra k O]
    (b t : ℕ) (large : ↑t ≤ Algebra.trdeg k (ResidueField O)) (small : Algebra.trdeg k O ≤ ↑(b+t : ℕ)) :
    ∃ (L : Type) (_ : Field L) (_ : IsSepClosed L) (_ : Algebra k L) (ψ : L →ₐ[k] O),
      letI := ψ.toAlgebra
      Algebra.trdeg L (Polynomial O) ≤ ↑(b+1 : ℕ) := by
  obtain ⟨E,_,_,u,le⟩ := exists_algHom_field_trdeg_residueField_le k O
  let : Algebra E O := u.toAlgebra
  have : IsScalarTower k E O := .of_algebraMap_eq fun z ↦ (u.commutes z).symm
  obtain ⟨v⟩ := exists_algHom_separableClosure_of_henselianLocalRing E O
  let L := SeparableClosure E
  let w : L →ₐ[k] O := v.restrictScalars k
  refine ⟨L,inferInstance,inferInstance,inferInstance,w,?_⟩
  let : Algebra L O := w.toAlgebra
  have : IsScalarTower E L O := .of_algebraMap_eq fun z ↦ (v.commutes z).symm
  have : IsScalarTower k L O := .of_algebraMap_eq fun z ↦ (w.commutes z).symm
  have : FaithfulSMul E L := (faithfulSMul_iff_algebraMap_injective E L).2 (algebraMap E L).injective
  have : FaithfulSMul L O := (faithfulSMul_iff_algebraMap_injective L O).2 (algebraMap L O).injective
  have : FaithfulSMul O O[X] := (faithfulSMul_iff_algebraMap_injective O O[X]).2 Polynomial.C_injective
  have EO : Algebra.trdeg E O ≤ b := by
    apply (Cardinal.add_nat_le_add_nat_iff t).mp
    rw [add_comm (Algebra.trdeg E O), ← Nat.cast_add]
    exact ((add_le_add (large.trans le) le_rfl).trans (trdeg_add_le (R := k) (S := E) (A := O))).trans small
  have h := trdeg_add_eq (A := O) E L
  rw [trdeg_eq_zero,zero_add] at h
  change Algebra.trdeg L O[X] ≤ ↑(b+1 : ℕ)
  rw [← trdeg_add_eq (A := O[X]) L O, Polynomial.trdeg_of_isDomain,h,Nat.cast_add_one]
  exact add_le_add_left EO _

/-- A positive transcendence degree in the residue field of a strictly
henselian domain supplies coefficients for which its polynomial line has
transcendence degree at most two. -/
theorem fourierNonclosed_polynomialCoefficientField (k O : Type) [Field k] [CommRing O] [IsDomain O]
    [HenselianLocalRing O] [IsSepClosed (ResidueField O)] [Algebra k O]
    (large : 1 ≤ Algebra.trdeg k (ResidueField O)) (small : Algebra.trdeg k O ≤ 2) :
    ∃ (L : Type) (_ : Field L) (_ : IsSepClosed L) (_ : Algebra k L) (ψ : L →ₐ[k] O),
      letI := ψ.toAlgebra
      Algebra.trdeg L (Polynomial O) ≤ 2 :=
  fourierPoint_polynomialCoefficientField k O 1 1 large small

end DimensionGrowth
