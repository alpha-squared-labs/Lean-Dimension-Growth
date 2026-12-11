/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPunctureStalkOrder
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalRankTests
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPunctureCoordinates
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeParameterDeckModel
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeParameterFunctionField
import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateResidue
import TauCeti.RingTheory.Valuation.RamificationGroup
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.LocalSchemeSections

/-! The original residual character is unramified at every labelled point in
its lisse open. Its trace-multiplied rational phase has reduced pole order zero there. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial Stacks.Curves IsLocalRing
open scoped Classical nonZeroDivisors
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EllipticArtinSchreier
open FixedSquareEllipticOpen Stacks.AlgebraicGeometry.ProjPolyChart ArtinSchreierTwist ArtinSchreierInfinity
attribute [local instance] MvPolynomial.gradedAlgebra primeParameterIntegralLine primeParameterSmoothLine primeParameterCurveLine
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

section Centre
variable (K : Type) [Field K] [IsAlgClosed K] (P : Finset (Point K 2))
local notation "Y" => binaryProjectiveLine K
local notation "U" => (coordinatePuncturedLine K P)
local notation "i" => parameterLineChart K

omit [IsAlgClosed K] in
private theorem parameterSpecGeneric :
    Spec.map (CommRingCat.ofHom (primeParameterFunctionFieldEquiv K).toRingHom) ≫
      (Y).fromSpecStalk (genericPoint (Y)) = rationalLinePoint K := by
  let a := IsLocalization.algEquiv (nonZeroDivisors K[X]) (Spec (.of K[X])).functionField (RatFunc K)
  let s := Spec.map (CommRingCat.ofHom a.toRingHom)
  have fac : Spec.map (CommRingCat.ofHom (primeParameterFunctionFieldEquiv K).toRingHom) =
       s ≫ Spec.map (i).functionFieldMap  := by
    rw [←Spec.map_comp]
    apply congrArg Spec.map
    ext t
    rfl
  rw [fac,Category.assoc,(i).SpecMap_functionFieldMap_fromSpecStalk,←Category.assoc]
  congr 1
  rw [Spec.fromSpecStalk_eq',←Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact a.commutes

theorem interiorParameterPlace_factor (x : Point K 2) (hx : x ∉ P) :
    ∃ m : Spec (.of (parameterPlace x).valuationSubring) ⟶ (U).toScheme,
      Spec.map (CommRingCat.ofHom (algebraMap (parameterPlace x).valuationSubring (RatFunc K))) ≫ m =
        puncturedLineGenericPoint K (U).ι := by
  let z := (Marmon.projectiveClosedPointEquiv x).val
  have hz : z ∈ U := (mem_coordinatePuncturedLine K P _).mpr fun y h ↦
    hx ((Marmon.projectiveClosedPointEquiv.injective (Subtype.ext h)) ▸ y.property)
  let := IsCurve.isDiscreteValuationRing_stalk_of_isClosed K (projToSpecCoeff K 1)
    (Marmon.projectiveClosedPointEquiv x).property
  let R := (Y).presheaf.stalk z
  let e := primeParameterFunctionFieldEquiv K
  let f := e.toRingHom.comp (algebraMap R (Y).functionField)
  have integral (a : R) : f a ∈ (parameterPlace x).valuationSubring := by
    have h := DFunLike.congr_fun (coordinatePoint_normalizedValuation K x z rfl)
      (algebraMap R (Y).functionField a)
    change (parameterPlace x) (e (algebraMap R (Y).functionField a)) ≤ 1
    rw [←show _ = (parameterPlace x) (e (algebraMap R (Y).functionField a)) from h]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one
      (IsDiscreteValuationRing.maximalIdeal R) a
  let g := f.codRestrict (parameterPlace x).valuationSubring.toSubring integral
  let l := Spec.map (CommRingCat.ofHom g) ≫ (Y).fromSpecStalk z
  have range : Set.range l ⊆ Set.range (U).ι := by
    rintro _ ⟨t,rfl⟩
    apply (Scheme.Opens.range_ι _).ge
    have h := (Set.ext_iff.mp (Y).range_fromSpecStalk ((Y).fromSpecStalk z
      (Spec.map (CommRingCat.ofHom g) t))).mp ⟨_,rfl⟩
    exact h.mem_open (U).isOpen hz
  refine ⟨IsOpenImmersion.lift (U).ι l range, (cancel_mono (U).ι).mp ?_⟩
  rw [Category.assoc,IsOpenImmersion.lift_fac,puncturedLineGenericPoint_comp]
  have h := (Y).SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec (Y)).specializes (Set.mem_univ z))
  rw [←parameterSpecGeneric K,←h,←Category.assoc]
  rw [←Category.assoc]
  congr 1
  rw [←Spec.map_comp,←Spec.map_comp]
  rfl
end Centre

section ValuedPoint
open CategoryTheory.Limits
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable (V : ValuationSubring F) (O : ValuationSubring L) (above : O.comap (algebraMap F L) = V)
local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap V F))
local notation "λ₀" => Spec.map (CommRingCat.ofHom (algebraMap O L))
local notation "b₀" => Spec.map (CommRingCat.ofHom (algebraMap F L))

include above in
private theorem inertia_fixes_valued_point {C U : Scheme.{0}} (c : C ⟶ U)
    [IsFinite c] [Etale c] (m : Spec (.of V) ⟶ U) (r : Spec (.of L) ⟶ C)
    (hbase : r ≫ c = (b₀) ≫ (η) ≫ m)
    (s : O.decompositionSubgroup F) (hs : s ∈ O.inertiaSubgroup F) :
    Spec.map (CommRingCat.ofHom s.val.toRingHom) ≫ r = r := by
  let i := (algebraMap F L).restrict V O (fun a ha ↦ (SetLike.ext_iff.mp above a).mpr ha)
  let j := Spec.map (CommRingCat.ofHom i)
  let e := MulSemiringAction.toRingHom (O.decompositionSubgroup F) O s
  let d := Spec.map (CommRingCat.ofHom e)
  let g := Spec.map (CommRingCat.ofHom s.val.toRingHom)
  have ij : (b₀) ≫ (η) = (λ₀) ≫ j := by rw [←Spec.map_comp,←Spec.map_comp]; rfl
  let sq : ValuativeCommSq c :=
    { R := O, K := L, i₁ := r, i₂ := j ≫ m, commSq := ⟨hbase.trans (by rw [←Category.assoc,ij,Category.assoc])⟩ }
  have proper : IsProper c := inferInstance
  rw [IsProper.eq_valuativeCriterion] at proper
  let lift := (proper.1.1.1 sq).some.default
  let a := lift.l
  have h₁ : (λ₀) ≫ a = r := lift.fac_left
  have h₂ : a ≫ c = j ≫ m := lift.fac_right
  have autom : d ≫ j = j := by
    rw [←Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    apply Subtype.ext
    exact s.val.commutes t.val
  have agree : specResidueToSpec O ≫ d = specResidueToSpec O := by
    rw [←Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact (ValuationSubring.mem_inertiaSubgroup_iff O s).mp hs
  have fixed : d ≫ a = a := eq_of_comp_eq_of_isOpenImmersion_diagonal c
    (by rw [Category.assoc,h₂,←Category.assoc,autom]) (by rw [←Category.assoc,agree])
  have square : g ≫ (λ₀) = (λ₀) ≫ d := by
    rw [←Spec.map_comp,←Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    exact (ValuationSubring.coe_decompositionSubgroup_smul O s t).symm
  change g ≫ r = r
  rw [←h₁,←Category.assoc,square,Category.assoc,fixed]

include above in
/-- Inertia for any prolongation fixes every finite étale fibre on an open
through which the valuation ring itself extends the original generic point. -/
private theorem genericInertiaOfValuedPoint
    [IsSepClosure F L] (Ω : Type) [Field Ω] [Algebra L Ω] [Algebra F Ω]
    [IsScalarTower F L Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]
    {U : Scheme.{0}} [ConnectedSpace U] (f : Spec (.of F) ⟶ U) (m : Spec (.of V) ⟶ U)
    (fac : (η) ≫ m = f) (s : O.decompositionSubgroup F) (hs : s ∈ O.inertiaSubgroup F) :
    etaleFundamentalGroupMap f (algebraicClosureGeometricPoint F Ω)
      (galoisEquivEtaleFundamentalGroup F L Ω s.val) = 1 := by
  let x := algebraicClosureGeometricPoint F Ω
  let g := galoisEquivEtaleFundamentalGroup F L Ω s.val
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext C
  apply ConcreteCategory.hom_ext
  intro t
  obtain ⟨p,hp⟩ := (finiteEtaleFiberProjectionEquiv f x C).surjective t
  let B := (finiteEtaleBaseChange f).obj C
  obtain ⟨y,hy⟩ := (ConcreteCategory.bijective_of_isIso ((finiteEtaleFiberIso F L Ω).hom.app B)).2 p
  let r := separableFiberEquiv F L Ω B y
  have hr : p.val = Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ r.val := by
    rw [←hy]; exact finiteEtaleFiberIso_apply F L Ω B y
  have hbase : (r.val ≫ pullback.fst C.hom f) ≫ C.hom = (b₀) ≫ (η) ≫ m := by
    rw [Category.assoc,pullback.condition,←Category.assoc,fac]
    exact congrArg (· ≫ f) r.property
  have fixed := inertia_fixes_valued_point V O above C.hom m _ hbase s hs
  change ((etaleFundamentalGroupMap f x g).asIso.app C).hom t = t
  rw [←hp]
  refine (etaleFundamentalGroupMap_finiteEtaleFiberProjection f x C g p).symm.trans ?_
  apply Subtype.ext
  change (((g.asIso.app _).hom p).val ≫ pullback.fst C.hom f) = p.val ≫ _
  refine (congrArg (· ≫ pullback.fst C.hom f)
    (galoisEquivEtaleFundamentalGroup_apply F L Ω B s.val p r.val hr)).trans ?_
  rw [hr]
  have eqRing : s.val.toAlgHom.toRingHom = s.val.toRingHom := RingHom.ext fun _ ↦ rfl
  simp only [Category.assoc,eqRing]
  exact congrArg (Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ ·) fixed
end ValuedPoint

/-- The actual valuation inertia in the absolute Galois group of K(T)
lies in the geometric monodromy kernel at each labelled point of the open. -/
theorem interiorParameterPlace_inertia {K : Type} [Field K] [IsAlgClosed K]
    (P : Finset (Point K 2)) (x : Point K 2) (hx : x ∉ P) (O : ValuationSubring (GenericPoint K))
    (above : O.comap (algebraMap (RatFunc K) (GenericPoint K)) = (parameterPlace x).valuationSubring) :
    (O.inertiaSubgroup (RatFunc K)).map (O.decompositionSubgroup (RatFunc K)).subtype ≤
      (curveGenericMonodromy K (coordinatePuncturedLine K P).ι).toMonoidHom.ker := by
  obtain ⟨m,hm⟩ := interiorParameterPlace_factor K P x hx
  rintro _ ⟨s,hs,rfl⟩
  exact genericInertiaOfValuedPoint (parameterPlace x).valuationSubring O above
    (AlgebraicClosure (RatFunc K)) _ m hm s hs


section Character
variable {k S M : Type} [Field k] [Fintype k] [Field S] [Finite S] [CharP S 2]
  [AddCommGroup M] [Module S M] {σ : Representation S (GeometricGroup (Alg k)) M}
  {P : Finset (Point (Alg k) 2)}
local instance : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
local instance : Algebra (ZMod (ringChar k)) k := ZMod.algebra _ _
local notation "j" => (coordinatePuncturedLine (Alg k) P).ι
local notation "F₀" => RatFunc (Alg k)

private theorem interiorPoleOfInertia (A : GenericCurveLocalSystem (Alg k) (j) σ)
    (v : RationalResidualPresentation σ) (x : Point (Alg k) 2)
    (kernel : ((extendedParameterPlace x).inertiaSubgroup (F₀)).map
      ((extendedParameterPlace x).decompositionSubgroup (F₀)).subtype ≤
      (curveGenericMonodromy (Alg k) (j)).toMonoidHom.ker) :
    reducedPoleOrder (parameterPlace x) (ringChar k)
      (algebraMap k (F₀) v.multiplier * v.phase) = 0 := by
  have := coordinatePlaceResidue_closed x
  let O := extendedParameterPlace x
  have hz := rationalCharacterSwan_traceParameter (parameterPlace x) O (extendedParameterPlace_over x)
    (parameterPlace_surjective x) v.additive v.equation v.primeCharacter v.nontrivial v.multiplier v.factors
  have hs := characterSwan_zero_of_unramified O (character v.additive v.equation) (by
    intro g hg
    have h1 := kernel hg
    change curveGenericMonodromy (Alg k) (j) g = 1 at h1
    have triv (m : M) : σ g m = m := A.fibre.injective (by rw [A.equivariant,h1,one_smul])
    obtain ⟨m,hm⟩ := v.identifies.toLinearEquiv.surjective 1
    have h := Representation.IntertwiningMap.isIntertwining _ _ v.identifies.toIntertwiningMap g m
    change v.identifies (σ g m) = (character v.additive v.equation g : S) * v.identifies m at h
    change v.identifies m = 1 at hm
    rw [triv,hm,mul_one] at h
    exact Units.ext h.symm)
  exact_mod_cast hz.symm.trans hs
theorem RationalResidualPresentation.interiorReducedPoleOrder (A : GenericCurveLocalSystem (Alg k) (j) σ)
    (v : RationalResidualPresentation σ) (x : Point (Alg k) 2) (hx : x ∉ P) :
    reducedPoleOrder (parameterPlace x) (ringChar k)
      (algebraMap k (F₀) v.multiplier * v.phase) = 0 := by
  exact interiorPoleOfInertia A v x (interiorParameterPlace_inertia P x hx _ (extendedParameterPlace_over x))

end Character
end DimensionGrowth.Fourier
