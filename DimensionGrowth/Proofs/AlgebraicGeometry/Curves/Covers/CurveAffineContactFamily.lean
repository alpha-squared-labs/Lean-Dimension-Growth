/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! The affine incidence family for sections on a curve chart. Its ambient
space is the product of the affine chart at all marked points and the
affine space of section coefficients. The equations impose one value at
every marked point and one derivative at each doubled point. -/

@[expose] public noncomputable section
open AlgebraicGeometry MvPolynomial TensorProduct
namespace DimensionGrowth.CurveInterpolation

variable {k A ι : Type} [Field k] [CommRing A] [Algebra k A] [Fintype ι] [DecidableEq ι]

/-- Coordinate ring of the product of the marked chart factors. -/
abbrev contactTupleRing (k A ι : Type) [Field k] [CommRing A] [Algebra k A] :=
  ⨂[k] (_ : Option ι), A

local notation "T" => contactTupleRing k A ι
local notation "P" => MvPolynomial (Option ι) T

/-- Evaluation of a regular function in one marked factor of the ambient
product, before the incidence equations are imposed. -/
def contactMarkedEval (i : Option ι) : A →ₐ[k] P :=
  (IsScalarTower.toAlgHom k T P).comp (PiTensorProduct.singleAlgHom (A := fun _ : Option ι ↦ A) i)

variable (D : Derivation k A A) (d : A) (w : Option ι → A)

/-- The universal value equation of a section with constant part `d` and
directions `w` in the marked factor `i`. -/
def contactValue (i : Option ι) : P :=
  contactMarkedEval i d + ∑ j, X j * contactMarkedEval i (w j)

/-- All value equations and the derivative equations at the doubled points. -/
def affineContactEquations : Option ι ⊕ ι → P :=
  Sum.elim (contactValue d w) (fun i ↦ contactValue (D d) (fun j ↦ D (w j)) (some i))

/-- Coordinate algebra of the incidence family on the affine chart. -/
abbrev affineContactAlgebra := P ⧸ Ideal.span (Set.range (affineContactEquations D d w))

/-- Restriction of ambient polynomials to the incidence subscheme. -/
abbrev contactQuotientMap : P →ₐ[k] affineContactAlgebra D d w := Ideal.Quotient.mkₐ k _

/-- Projection of the actual incidence scheme to its simply marked curve point. -/
def affineContactProjection : Spec (.of (affineContactAlgebra D d w)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (((contactQuotientMap D d w).comp (contactMarkedEval none)).toRingHom))

/-- Every rational point of this scheme gives a single section whose
values vanish at all marked points and whose derivative vanishes at each
of the doubled points. -/
theorem affineContactPoint_vanishing (z : affineContactAlgebra D d w →ₐ[k] k) :
    let ψ := z.comp (contactQuotientMap D d w)
    let x (i : Option ι) := ψ.comp (contactMarkedEval i)
    let g := d + ∑ j, ψ (X j) • w j
    (∀ i, x i g = 0) ∧ (∀ i, x (some i) (D g) = 0) := by
  let ψ := z.comp (contactQuotientMap D d w)
  have van (i : Option ι ⊕ ι) : ψ (affineContactEquations D d w i) = 0 := by
    change z (Ideal.Quotient.mk _ (affineContactEquations D d w i)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i)),map_zero]
  have specialize (i : Option ι) (a : A) (b : Option ι → A) :
      ψ (contactValue a b i) = (ψ.comp (contactMarkedEval i)) (a + ∑ j, ψ (X j) • b j) := by
    simp only [contactValue,map_add,map_sum,map_mul,map_smul,AlgHom.comp_apply,smul_eq_mul]
  constructor
  · intro i
    exact (specialize i d w).symm.trans (van (Sum.inl i))
  · intro i
    change (ψ.comp (contactMarkedEval (some i))) (D (d + ∑ j, ψ (X j) • w j)) = 0
    simp only [map_add,map_sum,map_smul,Derivation.map_smul] at *
    exact (specialize (some i) (D d) (fun j ↦ D (w j))).symm.trans (van (Sum.inr i))

private def tupleSpecialization (x : Option ι → A →ₐ[k] k) : T →ₐ[k] k :=
  let F := (MultilinearMap.mkPiAlgebra k (Option ι) k).compLinearMap (fun i ↦ (x i).toLinearMap)
  PiTensorProduct.liftAlgHom F (by simp [F]) (by intro a b; simp [F,Finset.prod_mul_distrib])

private lemma tupleSpecialization_single (x : Option ι → A →ₐ[k] k) (i : Option ι) (a : A) :
    tupleSpecialization x (PiTensorProduct.singleAlgHom (A := fun _ : Option ι ↦ A) i a) = x i a := by
  classical
  simp only [tupleSpecialization, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.liftAlgHom_apply,
    PiTensorProduct.lift.tprod,MultilinearMap.compLinearMap_apply,MultilinearMap.mkPiAlgebra_apply,
    AlgHom.toLinearMap_apply]
  change (∏ j, x j (Pi.mulSingle (M := fun _ : Option ι ↦ A) i a j)) = _
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ ne
    simp [Pi.mulSingle_eq_of_ne ne]
  · simp

/-- Conversely, a tuple of rational points and coefficients whose section
and marked derivatives vanish gives a rational point of the incidence
scheme. The marked projections and all coefficients have the prescribed
values. -/
theorem exists_affineContactPoint (x : Option ι → A →ₐ[k] k) (c : Option ι → k)
    (values : ∀ i, x i (d + ∑ j, c j • w j) = 0)
    (derivatives : ∀ i, x (some i) (D (d + ∑ j, c j • w j)) = 0) :
    ∃ z : affineContactAlgebra D d w →ₐ[k] k,
      (∀ i a, z (contactQuotientMap D d w (contactMarkedEval i a)) = x i a) ∧
      ∀ j, z (contactQuotientMap D d w (X j)) = c j := by
  let θ := tupleSpecialization x
  let ψ : P →ₐ[k] k := { eval₂Hom θ.toRingHom c with
    commutes' := fun r ↦ (eval₂Hom_C θ.toRingHom c (algebraMap k T r)).trans (θ.commutes r) }
  have mark (i : Option ι) (a : A) : ψ (contactMarkedEval i a) = x i a :=
    (eval₂Hom_C θ.toRingHom c _).trans (tupleSpecialization_single x i a)
  have coeff (i : Option ι) : ψ (X i) = c i := eval₂Hom_X' θ.toRingHom c i
  have zero (i : Option ι ⊕ ι) : ψ (affineContactEquations D d w i) = 0 := by
    cases i with
    | inl i => simpa [affineContactEquations,contactValue,mark,coeff,smul_eq_mul] using values i
    | inr i => simpa [affineContactEquations,contactValue,mark,coeff,smul_eq_mul] using derivatives i
  let z : affineContactAlgebra D d w →ₐ[k] k := Ideal.Quotient.liftₐ _ ψ
    (fun _ ha ↦ RingHom.mem_ker.mp (Ideal.span_le.mpr (Set.range_subset_iff.mpr
      fun i ↦ RingHom.mem_ker.mpr (zero i)) ha))
  exact ⟨z,mark,coeff⟩

/-- A section with numerator `a * b²` gives a distinguished rational
point of the family with all coefficient parameters zero. The simple
marking may be any zero of `a`, and every doubled marking is a zero of `b`. -/
theorem exists_affineContactPoint_of_square (a b : A) (x : Option ι → A →ₐ[k] k)
    (simple : x none a = 0) (double : ∀ i, x (some i) b = 0) :
    ∃ z : affineContactAlgebra D (a * b ^ 2) w →ₐ[k] k,
      (∀ i t, z (contactQuotientMap D (a * b ^ 2) w (contactMarkedEval i t)) = x i t) ∧
      ∀ j, z (contactQuotientMap D (a * b ^ 2) w (X j)) = 0 := by
  apply exists_affineContactPoint D _ w x (fun _ ↦ 0)
  · intro i
    cases i <;> simp [simple,double]
  · intro i
    simp [D.leibniz,sq,double]

/-- The product algebra of the finitely many marked chart factors is finite
type over the ground field. Products of elements in the individual factors
span its underlying module. -/
instance contactTupleRing_finiteType [Algebra.FiniteType k A] :
    Algebra.FiniteType k (contactTupleRing k A ι) := by
  classical
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType k A).out
  let h (i : Option ι) : A →ₐ[k] T := PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Option ι ↦ A) i
  let gens := Finset.univ.biUnion (fun i ↦ s.image (h i))
  let B := Algebra.adjoin k (gens : Set T)
  have mem (i : Option ι) (a : A) : h i a ∈ B := by
    have inclusion : (⊤ : Subalgebra k A) ≤ B.comap (h i) := by
      rw [← hs]
      apply Algebra.adjoin_le
      intro a ha
      exact Algebra.subset_adjoin (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩)
    exact inclusion trivial
  refine ⟨gens,top_unique (fun z _ ↦ ?_)⟩
  change z ∈ B
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    apply B.smul_mem
    have eq : PiTensorProduct.tprod k f = ∏ i, h i (f i) := by
      conv_lhs => rw [← Finset.univ_prod_mulSingle f, PiTensorProduct.tprod_prod]
      rfl
    rw [eq]
    exact B.prod_mem fun i _ ↦ mem i _
  | add a b ha hb => exact B.add_mem (ha trivial) (hb trivial)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- When the curve chart is of finite type, the incidence projection is
locally of finite type, so geometric points in its image lift. -/
instance affineContactProjection_locallyOfFiniteType [Algebra.FiniteType k A] :
    LocallyOfFiniteType (affineContactProjection D d w) := by
  let ξ := (contactQuotientMap D d w).comp (contactMarkedEval (k := k) (A := A) (ι := ι) none)
  have : Algebra.FiniteType k P := .trans (inferInstance : Algebra.FiniteType k T) inferInstance
  apply HasRingHomProperty.Spec_iff.mpr
  change RingHom.FiniteType (A := A) (B := affineContactAlgebra D d w) ξ.toRingHom
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k A)
  convert (RingHom.finiteType_algebraMap (A := k) (B := affineContactAlgebra D d w)).mpr inferInstance using 1
  ext r
  exact ξ.commutes r

end DimensionGrowth.CurveInterpolation
