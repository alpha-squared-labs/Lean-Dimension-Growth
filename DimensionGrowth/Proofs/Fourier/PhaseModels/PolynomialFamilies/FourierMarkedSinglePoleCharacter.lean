/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedMiddleTwistRank
import all DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedMiddleTwistRank
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalCharacterConductor
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierInteriorRationalConductor
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeParameterDeckModel
import StacksFrontier.AlgebraicGeometry.FunctionField.SectionsIntersectionStalks
import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateResidue
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! Single-pole Artin–Schreier tests on the original marked projective line. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial
open scoped Classical ENNReal
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity ArtinSchreierTwist FixedSquareEllipticOpen
open KloostermanPolynomialCover EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k S : Type} [Field k] [Fintype k] [Field S] [Finite S] [CharP S 2]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
local notation "K" => Alg k
local notation "F₀" => RatFunc (K)
variable (P : Finset (Point (Alg k) 2)) (inf : kloostermanInfinity (Alg k) ∈ P)
    (O : P → ValuationSubring (GenericPoint (Alg k)))
    (above : ∀ x : P, (O x).comap (algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k))) = (parameterPlace x.val).valuationSubring)
local notation "j" => (coordinatePuncturedLine (K) P).ι
local notation "I₀" y:arg => ((O y).inertiaSubgroup (F₀)).map ((O y).decompositionSubgroup (F₀)).subtype

include p above in
/-- The sheaf of the polynomial phase Xᵐ on the marked open has
conductor m at infinity and trivial inertia at every other marked point. -/
theorem infinityPoleCharacter (ψ : AddChar k S) (nt : ψ ≠ 1) (m : ℕ) (pos : 0 < m) (cop : p.Coprime m) :
    ∃ χ : GeometricGroup (K) →* Sˣ, Nonempty (GenericCurveLocalSystem (K) (j) (characterLine χ)) ∧
      coefficientSwan (O ⟨_,inf⟩) (characterLine χ) = m ∧
      ∀ y : P, y.val ≠ kloostermanInfinity (K) → I₀ y ≤ χ.ker := by
  let f := (Polynomial.X : Polynomial (K))^m
  have deg : f.natDegree = m := natDegree_X_pow m
  obtain ⟨z,root⟩ := ArtinSchreierTwist.exists_root k (GenericPoint (K))
    (algebraMap (F₀) (GenericPoint (K)) (value f))
  refine ⟨character ψ root,⟨(markedPolynomialCharacter P inf ψ f root).val⟩,?_,fun y ne ↦ ?_⟩
  · have h := polynomialCharacterSwan_eq_degree (p:=p) ψ nt f (deg.symm ▸ pos) (deg.symm ▸ cop) root
      (O ⟨_,inf⟩) (by simpa only [parameterPlace_atInfinity] using above ⟨_,inf⟩)
    rwa [deg] at h
  · exact polynomialCharacter_finiteInertia ψ f root (parameterPlace y.val)
      (fun eq ↦ ne ((parameterPlace_isInfinity y.val).mp eq)) (O y) (above y)

private theorem exists_nontrivialAddChar_extension (S : Type) [Field S] [Finite S] [CharP S 2] (odd : ringChar k ≠ 2) :
    ∃ (T : Type) (_ : Field T) (_ : Finite T) (_ : CharP T 2) (_ : Algebra S T) (ψ : AddChar k T), ψ ≠ 1 := by
  have diff : ringChar S ≠ ringChar k := (ringChar.eq S 2) ▸ odd.symm
  let a := AddChar.FiniteField.primitiveChar k S diff
  let T := CyclotomicField a.n S
  let : Finite T := inferInstanceAs (Finite (Polynomial.cyclotomic a.n S).SplittingField)
  let : CharP T 2 := charP_of_injective_algebraMap (algebraMap S T).injective 2
  have nt : a.char ≠ 1 := by simpa using a.prim (one_ne_zero : (1:k) ≠ 0)
  exact ⟨T,inferInstance,inferInstance,inferInstance,inferInstance,a.char,nt⟩

include p above in
/-- A finite cyclotomic extension of any prescribed finite coefficient field
of characteristic two supplies the additive character for every pole order. -/
theorem exists_infinityPoleCharacter_extension (S : Type) [Field S] [Finite S] [CharP S 2] (odd : ringChar k ≠ 2) :
    ∃ (T : Type) (_ : Field T) (_ : Finite T) (_ : CharP T 2) (_ : Algebra S T),
      ∀ m : ℕ, 0 < m → p.Coprime m → ∃ χ : GeometricGroup (K) →* Tˣ,
        Nonempty (GenericCurveLocalSystem (K) (j) (characterLine χ)) ∧
        coefficientSwan (O ⟨_,inf⟩) (characterLine χ) = m ∧
        ∀ y : P, y.val ≠ kloostermanInfinity (K) → I₀ y ≤ χ.ker := by
  obtain ⟨T,iF,iFin,iCh,alg,ψ,nt⟩ := exists_nontrivialAddChar_extension S odd
  exact ⟨T,iF,iFin,iCh,alg,fun m pos cop ↦ infinityPoleCharacter P inf O above ψ nt m pos cop⟩

omit [Fintype k] in
private theorem affineCoordinate_eq (x : Point (K) 2) (finite : x ≠ kloostermanInfinity (K)) :
    x = affineParameterPoint (x.rep 0 / x.rep 1) :=
  Marmon.projectiveClosedPointEquiv.injective (Subtype.ext ((coordinatePoint_projectiveChart (K) x finite).trans
    (projectiveRoot_coordinatePoint (K) _).symm))

private def finitePolePhase (a : K) (m : ℕ) : F₀ :=
  (value ((Polynomial.X - C a) ^ m))⁻¹

omit [Fintype k] in
private theorem finitePolePhase_order (a : K) (m : ℕ) :
    (parameterPlace (affineParameterPoint a)).ord (finitePolePhase a m) = -(m:ℤ) := by
  let v := (affineParameterPrime a).valuation (F₀)
  have ord : v.ord (value (Polynomial.X - C a)) = 1 := by
    have val : v (value (Polynomial.X - C a)) = WithZero.exp (-1:ℤ) := by
      change (affineParameterPrime a).valuation (F₀) _ = _
      rw [value,IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact (affineParameterPrime a).intValuation_singleton (X_sub_C_ne_zero a) rfl
    simp [Valuation.ord_def,val]
  rw [parameterPlace_atAffine]
  change v.ord ((algebraMap (Polynomial (K)) (F₀) ((Polynomial.X - C a)^m))⁻¹) = _
  rw [map_pow,v.ord_inv,v.ord_pow,←value,ord]
  simp

omit [Fintype k] in
private theorem finitePolePhase_regular (a : K) (m : ℕ) (y : Point (K) 2) (ne : y ≠ affineParameterPoint a) :
    finitePolePhase a m ∈ (parameterPlace y).valuationSubring := by
  apply (parameterPlace y).mem_valuationSubring_iff_ord_nonneg.mpr
  by_cases eq : y = kloostermanInfinity (K)
  · subst y
    rw [parameterPlace_atInfinity,finitePolePhase,Valuation.ord_inv,infinity_polynomial_ord]
    simp
  · have diff : y.rep 0 / y.rep 1 ≠ a := fun h ↦ ne ((affineCoordinate_eq y eq).trans (congrArg affineParameterPoint h))
    let v := affineParameterPrime (y.rep 0 / y.rep 1)
    have outside : Polynomial.X - C a ∉ v.asIdeal := by
      change Polynomial.X - C a ∉ Ideal.span {Polynomial.X - C (y.rep 0 / y.rep 1)}
      rw [←Polynomial.ker_evalRingHom]
      simpa [RingHom.mem_ker] using sub_ne_zero.mpr diff
    have val : v.valuation (F₀) (value (Polynomial.X - C a)) = 1 := v.valuation_eq_one_iff_notMem.mpr outside
    rw [parameterPlace,ite_eq_right eq,finitePolePhase,Valuation.ord_inv,value,map_pow,Valuation.ord_pow,
      ←value,Valuation.ord_def,val]
    simp

section Regular
open Stacks.Curves Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] primeParameterIntegralLine primeParameterSmoothLine primeParameterCurveLine MvPolynomial.gradedAlgebra
local notation "Y" => binaryProjectiveLine (K)
local notation "U₀" => coordinatePuncturedLine (K) P
local notation "ι₀" => primeParameterFunctionFieldEquiv (K)
local notation "evalU" => (ι₀).toRingHom.comp ((Y).germToFunctionField (U₀)).hom

omit [Fintype k] in
private theorem regularPhase_in_range (f : F₀)
    (regular : ∀ y : Point (K) 2, y ∉ P → f ∈ (parameterPlace y).valuationSubring) :
    f ∈ (evalU).range := by
  obtain ⟨r,hr⟩ := exists_germToFunctionField_eq_of_forall_mem_range (Y) (U₀) ((ι₀).symm f) (by
    rintro ⟨y,hy⟩
    by_cases gen : y = genericPoint (Y)
    · subst y
      refine ⟨(ι₀).symm f,?_⟩
      change ((Y).presheaf.stalkSpecializes _) _ = _
      simp
    have closed := curve_closedPoint_of_ne_generic (lineDimension (K)).le gen
    let x : Point (K) 2 := Marmon.projectiveClosedPointEquiv.symm ⟨y,closed⟩
    have eq : (Marmon.projectiveClosedPointEquiv x).val = y :=
      congrArg Subtype.val (Marmon.projectiveClosedPointEquiv.apply_symm_apply ⟨y,closed⟩)
    have off : x ∉ P := fun mem ↦ (mem_coordinatePuncturedLine (K) P y).mp hy ⟨x,mem⟩ eq
    let := IsCurve.isDiscreteValuationRing_stalk_of_isClosed (K) (projToSpecCoeff (K) 1) closed
    apply IsDiscreteValuationRing.exists_lift_of_le_one
    rw [coordinatePoint_normalizedValuation (K) x y eq.symm,Valuation.comap_apply]
    simpa using regular x off)
  exact ⟨r,(congrArg (ι₀) hr).trans ((ι₀).apply_symm_apply f)⟩

/-- The phase, as an element of the projective function field, is evaluated by a regular section
on the whole original open whenever its only possible poles are among the deleted points. -/
theorem regularRationalPhaseCharacterSystem (f : F₀)
    (regular : ∀ y : Point (K) 2, y ∉ P → f ∈ (parameterPlace y).valuationSubring)
    (ψ : AddChar k S) {z : GenericPoint (K)} (root : z^Fintype.card k-z = algebraMap (F₀) (GenericPoint (K)) f) :
    Nonempty (GenericCurveLocalSystem (K) (j) (characterLine (character ψ root))) := by
  let g := evalU
  let : Nontrivial Γ(Y,U₀) := g.domain_nontrivial
  let e := RingEquiv.ofBijective g.rangeRestrict ⟨fun _ _ eq ↦
    ((ι₀).injective.comp ((Y).germToFunctionField_injective (U₀))) (congrArg Subtype.val eq),
    g.rangeRestrict_surjective⟩
  have const (a : k) : algebraMap k (F₀) a ∈ g.range := by
    apply regularPhase_in_range P
    intro y _
    rw [IsScalarTower.algebraMap_apply k (K) (F₀)]
    exact Valuation.IsTrivialOn.valuation_algebraMap_le_one (parameterPlace y) (algebraMap k (K) a)
  let c := (algebraMap k (F₀)).codRestrict g.range const
  let := (e.symm.toRingHom.comp c).toAlgebra
  have constants (a : k) : g (algebraMap k Γ(Y,U₀) a) = algebraMap k (F₀) a :=
    congrArg Subtype.val (e.apply_symm_apply (c a))
  have hg : genericPoint (Y) ∈ (U₀) := ((genericPoint_spec (Y)).mem_open_set_iff (U₀).isOpen).mpr
    (by simpa using (inferInstance : Nonempty (U₀)))
  let u := (U₀).fromSpecStalkOfMem _ hg
  have fac : puncturedLineGenericPoint (K) (j) = Spec.map (CommRingCat.ofHom (ι₀).toRingHom) ≫ u := by
    apply (cancel_mono (j)).mp
    rw [Category.assoc,Scheme.Opens.fromSpecStalkOfMem_ι,puncturedLineGenericPoint_comp,parameterSpecGeneric]
  have square : (curveGeometricGenericPoint (K) (j)).hom ≫ (U₀).toSpecΓ =
      Spec.map (CommRingCat.ofHom ((algebraMap (F₀) (AlgebraicClosure (F₀))).comp g)) := by
    change (Spec.map _ ≫ puncturedLineGenericPoint (K) (j)) ≫ _ = _
    rw [fac,Category.assoc,Category.assoc,Scheme.Opens.fromSpecStalkOfMem_toSpecΓ,←Spec.map_comp,←Spec.map_comp]
    rfl
  obtain ⟨r,val⟩ := regularPhase_in_range P f regular
  exact ⟨(genericCharacterLine (j) ψ root r (finiteEtale_fibre k Γ(Y,U₀) r).1 g constants _ square val).val⟩
end Regular

include p above in
/-- Every marked point supports a single pole of prescribed order on the original open. The character is unramified at each other marked point. -/
theorem markedSinglePoleCharacter (x : P) (ψ : AddChar k S) (nt : ψ ≠ 1) (m : ℕ) (pos : 0 < m) (cop : p.Coprime m) :
    ∃ χ : GeometricGroup (K) →* Sˣ, Nonempty (GenericCurveLocalSystem (K) (j) (characterLine χ)) ∧
      coefficientSwan (O x) (characterLine χ) = m ∧ ∀ y : P, y ≠ x → I₀ y ≤ χ.ker := by
  by_cases eq : x.val = kloostermanInfinity (K)
  · have inf := eq ▸ x.property
    obtain ⟨χ,L,c,away⟩ := infinityPoleCharacter P inf O above ψ nt m pos cop
    have same : x = ⟨_,inf⟩ := Subtype.ext eq
    exact ⟨χ,L,same ▸ c,fun y ne ↦ away y (fun h ↦ ne (Subtype.ext (h.trans eq.symm)))⟩
  let a := x.val.rep 0 / x.val.rep 1
  have atPoint : x.val = affineParameterPoint a := affineCoordinate_eq x.val eq
  let f := finitePolePhase a m
  obtain ⟨z,root⟩ := ArtinSchreierTwist.exists_root k (GenericPoint (K)) (algebraMap (F₀) (GenericPoint (K)) f)
  have := coordinatePlaceResidue_closed x.val
  refine ⟨character ψ root,regularRationalPhaseCharacterSystem P f (fun y off ↦ finitePolePhase_regular a m y (fun h ↦ off ((h.trans atPoint.symm).symm ▸ x.property))) ψ root,
    rationalCharacterSwan_pole (parameterPlace x.val) (O x) (above x) (parameterPlace_surjective x.val) ψ nt root pos cop
      (atPoint ▸ finitePolePhase_order a m),?_⟩
  intro y ne
  have reg := finitePolePhase_regular a m y.val (fun h ↦ ne (Subtype.ext (h.trans atPoint.symm)))
  have mem : algebraMap (F₀) (GenericPoint (K)) f ∈ O y := (SetLike.ext_iff.mp (above y) f).mpr reg
  have h := inertia_le_character_ker ψ root (O y).valuation (((O y).valuation_le_one_iff _).mpr mem)
  rwa [(O y).valuationSubring_valuation] at h

include p above in
/-- One finite coefficient extension supplies the tests for every point and every
positive pole order prime to the characteristic, on the original punctured line. -/
theorem exists_markedSinglePoleCharacter_extension (S : Type) [Field S] [Finite S] [CharP S 2] (odd : ringChar k ≠ 2) :
    ∃ (T : Type) (_ : Field T) (_ : Finite T) (_ : CharP T 2) (_ : Algebra S T),
      ∀ (x : P) (m : ℕ), 0 < m → p.Coprime m → ∃ χ : GeometricGroup (K) →* Tˣ,
        Nonempty (GenericCurveLocalSystem (K) (j) (characterLine χ)) ∧
        coefficientSwan (O x) (characterLine χ) = m ∧ ∀ y : P, y ≠ x → I₀ y ≤ χ.ker := by
  obtain ⟨T,iF,iFin,iCh,alg,ψ,nt⟩ := exists_nontrivialAddChar_extension S odd
  exact ⟨T,iF,iFin,iCh,alg,fun x m pos cop ↦ markedSinglePoleCharacter P O above x ψ nt m pos cop⟩

end DimensionGrowth.Fourier
