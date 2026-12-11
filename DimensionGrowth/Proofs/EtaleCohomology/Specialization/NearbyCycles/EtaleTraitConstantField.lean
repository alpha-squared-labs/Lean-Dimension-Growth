/-
Portions adapted from Tau Ceti, FieldTheory/Minpoly/IsIntegrallyClosedIn,
FieldTheory/AlgebraicClosure and RingTheory/TensorProduct/Reduced.
Copyright (c) 2026 The Tau Ceti contributors. Apache 2.0 license.
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleParameterExactConstants
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleParameterGalois
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldStalkInvariants
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import TauCeti.FieldTheory.PurelyInseparable.TensorProduct
import TauCeti.RingTheory.Localization.TensorProduct
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-! Connectedness of the constant extension of the geometric parameter
trait in SGA 7 I, Exp. I, 4.2(ii)(a). -/

@[expose] public noncomputable section
open IntermediateField IsLocalRing
open scoped TensorProduct
namespace DimensionGrowth.EtaleNearbyCycles

private theorem finite_disjoint {K F Ω : Type} [Field K] [Field F] [Field Ω]
    [Algebra K F] [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω]
    [IsIntegrallyClosedIn K F] (N : IntermediateField K Ω) [FiniteDimensional K N]
    [Algebra.IsSeparable K N] : N.LinearDisjoint F := by
  let pb := Field.powerBasisOfFiniteOfSeparable K N
  let x : Ω := pb.gen
  have hx : IsIntegral K x := pb.isIntegral_gen.map N.val
  have eq : (minpoly K x).map (algebraMap K F) = minpoly F x := by
    refine minpoly.map_algebraMap hx ((Polynomial.lifts_iff_coeff_lifts _).2 fun n ↦
      IsIntegrallyClosedIn.isIntegral_iff.1 ?_)
    exact Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic hx) (minpoly.monic hx.tower_top)
      (minpoly.dvd_map_of_isScalarTower K F x) n
  have degree : (minpoly F x).natDegree = pb.dim := by
    rw [← eq,Polynomial.natDegree_map_eq_of_injective (algebraMap K F).injective,
      ← IntermediateField.minpoly_eq,pb.natDegree_minpoly]
  let b := pb.basis.reindex (finCongr degree.symm)
  have hb : N.val ∘ b = fun j : Fin (minpoly F x).natDegree ↦ x ^ (j : ℕ) := by
    ext j
    simp only [b,Function.comp_apply,Module.Basis.reindex_apply,PowerBasis.coe_basis,
      finCongr_symm_apply,Fin.val_cast,IntermediateField.coe_val,IntermediateField.coe_pow,x]
  exact .of_basis_left b (hb ▸ linearIndependent_pow x)

private theorem separable_tensor_domain (K F L : Type) [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [IsIntegrallyClosedIn K F] [Algebra.IsSeparable K L] :
    IsDomain (L ⊗[K] F) := by
  let Ω := AlgebraicClosure F
  let e : L →ₐ[K] Ω := IsAlgClosed.lift
  have : Algebra.IsSeparable K e.fieldRange := AlgEquiv.Algebra.isSeparable e.equivFieldRange
  have dis : e.fieldRange.LinearDisjoint F := by
    rw [IntermediateField.linearDisjoint_iff]
    apply Subalgebra.LinearDisjoint.of_linearDisjoint_finite_left
    intro A hA finite
    let N : IntermediateField K Ω := Algebra.IsAlgebraic.toIntermediateField A
    have : FiniteDimensional K N := finite
    have le : N ≤ e.fieldRange := hA
    have : Algebra.IsSeparable K N := Algebra.IsSeparable.of_algHom (f := IntermediateField.inclusion le)
    exact finite_disjoint N
  have : IsDomain (e.fieldRange ⊗[K] F) := dis.isDomain
  exact (Algebra.TensorProduct.congr e.equivFieldRange (AlgEquiv.refl : F ≃ₐ[K] F)).toMulEquiv.isDomain

private theorem separable_tensor_reduced {k L : Type} [Field k] [Field L] [Algebra k L]
    [Algebra.IsSeparable k L] (A : Type) [CommRing A] [IsReduced A] [Algebra k A] :
    IsReduced (A ⊗[k] L) := by
  apply IsReduced.tensorProduct_of_flat_of_forall_fg
  intro B hB
  let : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.FiniteType k B := ⟨B.fg_top.mpr hB⟩
  have : Algebra.IsSeparable k B := Algebra.IsSeparable.of_algHom (E' := L) (f := B.val)
  have : Algebra.FormallyEtale k B := Algebra.FormallyEtale.of_isSeparable k B
  have : Algebra.Etale k B := ⟨inferInstance,Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  exact TauCeti.isReduced_of_smooth A (A ⊗[k] B)

private theorem rational_tensor_reduced (K C : Type) [Field K] [Field C] [Algebra K C] (k : ℕ) :
    IsReduced (FractionRing (MvPolynomial (Fin k) K) ⊗[K] C) := by
  let P := MvPolynomial (Fin k) K
  let F := FractionRing P
  have : IsDomain (P ⊗[K] C) :=
    ((Algebra.TensorProduct.comm K P C).trans
      ((MvPolynomial.algebraTensorAlgEquiv K C).restrictScalars K)).toMulEquiv.isDomain
  let f : P ⊗[K] C →ₐ[K] F ⊗[K] C := Algebra.TensorProduct.map (IsScalarTower.toAlgHom K P F) (AlgHom.id K C)
  algebraize [f.toRingHom]
  have := TauCeti.IsLocalization.tensorProduct_tensorProduct_of_algebraMap_eq K C (nonZeroDivisors P) F rfl
  let e := IsLocalization.algEquiv (Algebra.algebraMapSubmonoid (P ⊗[K] C) (nonZeroDivisors P))
    (F ⊗[K] C) (Localization (Algebra.algebraMapSubmonoid (P ⊗[K] C) (nonZeroDivisors P)))
  exact isReduced_of_injective e e.injective

private theorem geometric_constant_field (K : Type) [Field K] (k : ℕ) (E : Type) [Field E]
    [Algebra K E] [Algebra (FractionRing (MvPolynomial (Fin k) K)) E]
    [IsScalarTower K (FractionRing (MvPolynomial (Fin k) K)) E] [IsIntegrallyClosedIn K E]
    [Algebra.IsSeparable (FractionRing (MvPolynomial (Fin k) K)) E] :
    IsField (AlgebraicClosure K ⊗[K] E) := by
  let F := FractionRing (MvPolynomial (Fin k) K)
  let C := AlgebraicClosure K
  have : IsReduced (F ⊗[K] C) := rational_tensor_reduced K C k
  have : IsReduced ((F ⊗[K] C) ⊗[F] E) := separable_tensor_reduced (F ⊗[K] C)
  let e := (Algebra.TensorProduct.cancelBaseChange K F F E C).symm.trans
    (Algebra.TensorProduct.comm F E (F ⊗[K] C))
  let swap := Algebra.TensorProduct.comm K C E
  have : IsReduced (C ⊗[K] E) := isReduced_of_injective (e.toRingHom.comp swap.toRingHom) (e.injective.comp swap.injective)
  let S := separableClosure K C
  have : IsDomain (S ⊗[K] E) := separable_tensor_domain K E S
  have : IsDomain (C ⊗[K] E) := TauCeti.IsPurelyInseparable.isDomain_tensorProduct_of_isDomain_tensorProduct S C E
  let : Algebra E (C ⊗[K] E) := Algebra.TensorProduct.rightAlgebra
  have : Algebra.IsIntegral E (C ⊗[K] E) := (Algebra.TensorProduct.commRight K E C).isIntegral_iff.mp inferInstance
  exact isField_of_isIntegral_of_isField' (Field.toIsField E)

/-- Over a strictly henselian trait, the geometric generic fibre of the parameter trait is the spectrum
of a field (SGA 7 I, Exp. I, 4.2(ii)(a)). -/
theorem parameterConstantExtension_isField (R : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [HenselianLocalRing R] [IsSepClosed (ResidueField R)] (k : ℕ) :
    IsField (parameterConstantExtension R k) := by
  let K := FractionRing R
  let E := FractionRing (geometricParameterRing R k)
  let F := FractionRing (MvPolynomial (Fin k) K)
  have : IsIntegrallyClosedIn K E := geometricParameter_exactConstants R k
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq' (R := K) (S := F) (A := E) rfl
  exact geometric_constant_field K k E

section Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DimensionGrowth.EtaleCompactSections
variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [IsSepClosed (ResidueField R)] (k : ℕ)
local notation "Ξ" => parameterConstantExtension R k
local notation "Σ" => Spec (CommRingCat.of Ξ)
local instance : Field Ξ := (parameterConstantExtension_isField R k).toField

local notation "K₀" => FractionRing R
local notation "P₀" => MvPolynomial (Fin k) K₀
local notation "L₀" => FractionRing P₀
local notation "E₀" => FractionRing (geometricParameterRing R k)
local instance : Algebra E₀ Ξ := Algebra.TensorProduct.rightAlgebra
local instance : Algebra L₀ Ξ := ((algebraMap E₀ Ξ).comp (algebraMap L₀ E₀)).toAlgebra

/-- The affine dimension estimate in 4.2(ii)(b) after base change to
the actual geometric generic field over the new parameter trait. -/
theorem parameterGeometricFibre_dimension (d : ℕ) (A : Type) [CommRing A]
    [Algebra K₀ A] [Algebra.FiniteType K₀ A] [Algebra P₀ A] [IsScalarTower K₀ P₀ A]
    (bound : ringKrullDim A ≤ ((k+d : ℕ) : WithBot ℕ∞)) :
    ringKrullDim ((L₀ ⊗[P₀] A) ⊗[L₀] AlgebraicClosure Ξ) ≤ d := by
  have : IsScalarTower L₀ E₀ Ξ := IsScalarTower.of_algebraMap_eq' (R := L₀) (S := E₀) (A := Ξ) rfl
  have : Algebra.IsIntegral E₀ Ξ :=
    (Algebra.TensorProduct.commRight K₀ E₀ (AlgebraicClosure K₀)).isIntegral_iff.mp inferInstance
  have : Algebra.IsAlgebraic L₀ Ξ := Algebra.IsAlgebraic.trans L₀ E₀ Ξ
  have : Algebra.IsAlgebraic L₀ (AlgebraicClosure Ξ) := Algebra.IsAlgebraic.trans L₀ Ξ _
  exact geometricProjection_bound K₀ k d A bound (AlgebraicClosure Ξ)

/-- SGA 7 I, 4.2(ii)(a): the absolute Galois group of the geometric
generic field of the parameter trait is pro-p. -/
theorem parameterConstantField_proP (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p]
    (U : OpenNormalSubgroup (Gal(SeparableClosure Ξ/Ξ))) :
    IsPGroup p (Gal(SeparableClosure Ξ/Ξ) ⧸ U.toSubgroup) :=
  parameterConstantExtension_quotientGalois R k Ξ (RingHom.id Ξ) Function.surjective_id p U

/-- For the field of (a), the descent in 4.2(ii)(c) gives vanishing of
total cohomology from vanishing of the higher direct image at its
geometric point, for coefficients in which p is invertible. -/
theorem parameterConstantField_vanishing_of_stalk {Λ : Type} [CommRing Λ] (p : ℕ)
    [Fact p.Prime] [CharP (ResidueField R) p] (unit : IsUnit (p : Λ))
    {X : Scheme.{0}} (f : X ⟶ Σ) (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ)) (q : ℕ)
    (zero : IsZero ((EtaleLinearHom.geometricStalks Σ Λ (default : Σ)).obj
      (((EtaleBaseChange.push f Λ).rightDerived q).obj F))) :
    IsZero ((((sheafSections X.smallEtaleTopology (ModuleCat.{0} Λ)).obj (op (baseObject X))).rightDerived q).obj F) :=
  EtaleField.proP_vanishing_of_stalk Ξ p unit (parameterConstantField_proP R k p) f F q zero

/-- The invariant description of cohomology over the very field in
4.2(ii)(a), at the geometric point defined by its separable closure. -/
@[no_expose] def parameterConstantField_cohomologyInvariants {Λ : Type} [CommRing Λ] (p : ℕ)
    [Fact p.Prime] [CharP (ResidueField R) p] (unit : IsUnit (p : Λ))
    {X : Scheme.{0}} (f : X ⟶ Σ) (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ)) (q : ℕ) :
    ((((sheafSections X.smallEtaleTopology (ModuleCat.{0} Λ)).obj (op (baseObject X))).rightDerived q).obj F) ≃ₗ[Λ]
      EtaleField.fieldStalkInvariants Ξ (((EtaleBaseChange.push f Λ).rightDerived q).obj F) :=
  EtaleField.proP_cohomologyInvariants Ξ p unit (parameterConstantField_proP R k p) f F q

end Descent

end DimensionGrowth.EtaleNearbyCycles
