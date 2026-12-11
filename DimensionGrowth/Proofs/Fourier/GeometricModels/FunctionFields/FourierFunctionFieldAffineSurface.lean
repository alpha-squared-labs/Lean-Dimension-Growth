/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierArithmeticSurfaceStalk
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineDomainFiniteModels

/-! Arithmetic affine étale cohomology from geometric affine bounds, and its
specialization to geometric rational function fields. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections Stacks.EtaleCohomology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
section Arithmetic
variable (E : Type) [Field E] [NeZero (2 : E)] (m c : ℕ)
local notation "A" => MvPolynomial (Fin (m+1)) E
local notation "X" => Spec (.of (A))
local notation "Ab₁" => AddCommGrpCat.{1}
local notation "jₚ" t:arg => Spec.map (CommRingCat.ofHom (algebraMap (A) (Localization.Away t)))

omit [NeZero (2 : E)] in
private theorem principal_counit
    (lower : ∀ {Y : Scheme.{0}} [IsAffine Y] (f : Y ⟶ Spec (.of E)) [LocallyOfFiniteType f],
      topologicalKrullDim Y ≤ m → FourierAnnihilatorBound Y 2 (c+m)) (t : A) (nz : t ≠ 0) (F : Sheaf (X).smallEtaleTopology Ab₁)
    (ann : 2 • 𝟙 F = 0) :
    Function.Bijective (Sheaf.H.map ((extensionByZeroAdj.{0,0} (jₚ t)).counit.app F) (c+(m+1)+1)) := by
  let I : Ideal (A) := Ideal.span {t}
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  refine fourierClosedSupport_counitBijective i (jₚ t) ?_ F (c+(m+1)) ?_
  · change Set.range (PrimeSpectrum.comap (algebraMap (A) (Localization.Away t))) = (Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)))ᶜ
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away t) t,PrimeSpectrum.basicOpen_eq_zeroLocus_compl,
      range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
    exact congrArg (fun Z : Set (PrimeSpectrum (A)) ↦ Zᶜ) (PrimeSpectrum.zeroLocus_span ({t} : Set (A))).symm
  · intro q hq
    have := etaleAbelianInverseImage_additive.{0,0} i
    have hz := coefficientAnnihilator_map (etaleAbelianInverseImage.{0,0} i) ann
    have dim := fourierAffineQuotient_dimension m I (fun h ↦ nz (Ideal.span_singleton_eq_bot.mp h))
    let f := Spec.algebraMap E ((A) ⧸ I)
    have : LocallyOfFiniteType f := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType E ((A) ⧸ I)))
    have bound := lower f dim
    apply bound _ hz q
    rcases hq with rfl | hq
    · omega
    · have := Set.mem_singleton_iff.mp hq
      omega

/-- The affine-space induction step over an arithmetic field. The closed
principal complement uses the previous arithmetic dimension, and finite
models use the geometric bound in the new dimension. -/
private theorem arithmeticSpace_succ (geom : FourierGeometricAffineBound (m+1))
    (base : FourierAnnihilatorBound (Spec (.of E)) 2 c)
    (lower : ∀ {Y : Scheme.{0}} [IsAffine Y] (f : Y ⟶ Spec (.of E)) [LocallyOfFiniteType f],
      topologicalKrullDim Y ≤ m → FourierAnnihilatorBound Y 2 (c+m)) :
    FourierAnnihilatorBound (X) 2 (c+(m+1)) := by
  apply fourierAffineDomain_binaryBound_of_finiteModels (A) (c+(m+1)) (principal_counit E m c lower)
  intro T p _ _
  have : IsAffine T := isAffine_of_isAffineHom p
  let f := p ≫ Spec.algebraMap E (A)
  have dim : topologicalKrullDim T ≤ ↑(m+1) := by
    apply (quasiFinite_dimension_le p).trans
    change topologicalKrullDim (PrimeSpectrum (A)) ≤ ↑(m+1 : ℕ)
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  let F := (constantSheaf T.smallEtaleTopology (ModuleCat.{0} (ZMod 2))).obj (ModuleCat.of (ZMod 2) (ZMod 2))
  have van := fourierArithmeticAffine_smallBound E f geom dim F c base 1 (c+(m+1)+1)
    (coefficientAnnihilator_of_ring F (by simpa only [pow_one] using ZMod.natCast_self 2)) (by omega)
  exact (fourierFiniteModel_constantCohomology T (c+(m+1)+1)).symm.injective.subsingleton

omit [NeZero (2 : E)] in
private theorem arithmeticAffine_of_space (d : ℕ)
    (space : FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin d) E))) 2 (c+d))
    {Y : Scheme.{0}} [IsAffine Y] (f : Y ⟶ Spec (.of E)) [LocallyOfFiniteType f]
    (dim : topologicalKrullDim Y ≤ d) : FourierAnnihilatorBound Y 2 (c+d) := by
  obtain ⟨i,le,π,fin,_⟩ := EtaleNearbyCycles.finiteProjection_to_affineSpace f d dim
  let φ := (MvPolynomial.killCompl (R := E) (Fin.castLE_injective le)).toRingHom
  let j := Spec.map (CommRingCat.ofHom φ)
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ fun P ↦
    ⟨MvPolynomial.rename (Fin.castLE le) P,MvPolynomial.killCompl_rename_app _ P⟩
  exact (space.finite j).finite π

private theorem arithmeticSpace_bound (base : FourierAnnihilatorBound (Spec (.of E)) 2 c)
    (geom : ∀ i, 0 < i → i ≤ m → FourierGeometricAffineBound i) :
    FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin m) E))) 2 (c+m) := by
  induction m with
  | zero =>
    let e := (MvPolynomial.isEmptyAlgEquiv E (Fin 0)).symm
    have : Module.Finite E (MvPolynomial (Fin 0) E) := Module.Finite.equiv e.toLinearEquiv
    let g := Spec.algebraMap E (MvPolynomial (Fin 0) E)
    have : IsFinite g := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
    exact base.finite g
  | succ m ih =>
    apply arithmeticSpace_succ E m c (geom _ (by omega) le_rfl) base
    intro Z _ g _ h
    apply arithmeticAffine_of_space E c m _ g h
    exact ih (fun i pos le ↦ geom i pos (by omega))

/-- If the geometric affine bounds hold through dimension m, a field of
binary cohomological dimension at most c has affine bound c+m in dimension m
for every abelian sheaf killed by a fixed power of two. -/
theorem fourierArithmeticAffine_binaryPowerBound
    (base : FourierAnnihilatorBound (Spec (.of E)) 2 c)
    (geom : ∀ i, 0 < i → i ≤ m → FourierGeometricAffineBound i)
    {Y : Scheme.{0}} [IsAffine Y] (f : Y ⟶ Spec (.of E)) [LocallyOfFiniteType f]
    (dim : topologicalKrullDim Y ≤ m) (a : ℕ) : FourierAnnihilatorBound Y (2^a) (c+m) := by
  exact (arithmeticAffine_of_space E c m (arithmeticSpace_bound E m c base geom) f dim).pow a

end Arithmetic

variable (k E : Type) [Field k] [IsAlgClosed k] [NeZero (2 : k)] [Field E]
    [Algebra (RatFunc k) E] [Algebra.IsAlgebraic (RatFunc k) E]

include k in
/-- The affine plane over an algebraic extension of k(t) has binary
cohomological dimension at most three. -/
theorem fourierFunctionField_affinePlaneBound :
    FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin 2) E))) 2 3 := by
  let φ := (algebraMap (RatFunc k) E).comp (algebraMap k (RatFunc k))
  have : NeZero (2 : E) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2 : k))⟩
  apply arithmeticSpace_succ E 1 1 fourierGeometricAffineBound_two (fourierFunctionField_binaryBound k E)
  intro Z _ g _ h
  simpa only [pow_one] using fourierFunctionField_affineCurveBound k E g h 1

include k in
/-- Every abelian sheaf of fixed binary-power exponent on a finite type affine
surface over an algebraic extension of k(t) has zero cohomology above degree three. -/
theorem fourierFunctionField_affineSurfaceBound {Y : Scheme.{0}} [IsAffine Y] (f : Y ⟶ Spec (.of E))
    [LocallyOfFiniteType f] (dim : topologicalKrullDim Y ≤ 2) (a : ℕ) :
    FourierAnnihilatorBound Y (2^a) 3 :=
  (arithmeticAffine_of_space E 1 2 (fourierFunctionField_affinePlaneBound k E) f dim).pow a

end DimensionGrowth
