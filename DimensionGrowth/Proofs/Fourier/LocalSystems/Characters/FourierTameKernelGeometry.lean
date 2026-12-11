/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveOddCharacterCover
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierProjectiveUnramified
public import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroProjectiveLine
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.ProjectiveLine
public import StacksFrontier.AlgebraicGeometry.Curves.RiemannHurwitzFormula
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveCoverConstantCohomology
public import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso

/-! Smooth compactification of the monodromy kernel and the Riemann–Hurwitz criterion
on the actual boundary of this cover. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Fourier
open EtaleCompactSections.ParameterProjectiveLine EllipticArtinSchreier
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {K : Type} [Field K] [IsAlgClosed K] {U : Scheme.{0}}
    [irr : IrreducibleSpace U] (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]


local instance : IsIntegral (binaryProjectiveLine K) := lineIntegral K
local instance : IsProper (projToSpecCoeff K 1) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff K 1
local instance : Smooth (projToSpecCoeff K 1) := smooth_projToSpecCoeff K 1
local instance : IsCurve K (projToSpecCoeff K 1) := { topologicalKrullDim_eq_one := lineDimension K }

/-- Every connected finite étale cover of a nonempty open of the coordinate line has a smooth
proper compactification finite over the original binary projective line, with the actual open
given by its cartesian inverse image. -/
theorem nonempty_puncturedLine_coverCompactification (Y : FiniteEtaleOver U) [conn : ConnectedSpace Y.left] :
    Nonempty (CoverCompactification K (projToSpecCoeff K 1) j Y.hom) := by
  have : Nonempty U := @IrreducibleSpace.toNonempty U _ irr
  have : ConnectedSpace ((𝟭 Scheme).obj Y.left) := conn
  have : IsCurve K (j ≫ (projToSpecCoeff K 1)) := isCurve_comp_of_isOpenImmersion_of_nonempty K (projToSpecCoeff K 1) j
  have : Smooth (j ≫ (projToSpecCoeff K 1)) := inferInstance
  exact nonempty_coverCompactification K (j ≫ (projToSpecCoeff K 1)) (projToSpecCoeff K 1) j rfl Y.hom

variable {V : Scheme.{0}} (f : V ⟶ U) [IsFinite f] [Etale f] [conn : ConnectedSpace V]
    (C : CoverCompactification K (projToSpecCoeff K 1) j f)

omit [IsAlgClosed K] irr [IsFinite f] in
include conn in
private theorem model_etaleOnOpen : ∃ O : C.Vb.Opens, Nonempty O ∧ Etale (O.ι ≫ C.fb) := by
  have : Nonempty V := @ConnectedSpace.toNonempty V _ conn
  let O := C.j.opensRange
  let i := C.j.isoOpensRange
  have eq : i.hom ≫ O.ι = C.j := Scheme.Hom.isoOpensRange_hom_ι C.j
  have h : Etale (i.hom ≫ (O.ι ≫ C.fb)) := by rw [←Category.assoc,eq,C.w]; infer_instance
  exact ⟨O,⟨⟨C.j (Classical.arbitrary V),⟨_,rfl⟩⟩⟩,
    (MorphismProperty.cancel_left_of_respectsIso (P := @Etale) i.hom _).mp h⟩

omit [IsAlgClosed K] in
include conn irr in
/-- Every downstairs puncture has a preimage among the actual missing points of the smooth
compactification. In particular there are at least two boundary points when the base has two. -/
theorem CoverCompactification.boundary_surjective :
    ∃ b : {z : C.Vb // z ∉ Set.range C.j} → punctures K j, Function.Surjective b ∧
      ∀ z, (b z).val = C.fb z.val := by
  have : Nonempty U := @IrreducibleSpace.toNonempty U _ irr
  have : IsCurve K (j ≫ (projToSpecCoeff K 1)) := isCurve_comp_of_isOpenImmersion_of_nonempty K (projToSpecCoeff K 1) j
  have : IsDominant C.fb := by
    obtain ⟨hd,-⟩ := ((genericallyEtale_tfae C.q (projToSpecCoeff K 1) C.fb C.hq).out 4 5 (by rfl) (by rfl)).mp (model_etaleOnOpen j f C)
    exact hd
  have onto := (surjective_of_isDominant_of_isClosed_range C.fb C.fb.isClosedMap.isClosed_range).1
  have : IsIntegral C.Vb := C.isCurve.toIsVariety.toIsIntegral
  have rangeEq := preimage_opensRange_eq_of_comp_eq K (projToSpecCoeff K 1) j f C.q C.j C.fb C.w C.hq
  have mem (x : C.Vb) : C.fb x ∈ Set.range j ↔ x ∈ Set.range C.j := SetLike.ext_iff.mp rangeEq x
  refine ⟨fun x ↦ ⟨C.fb x,fun z ↦ x.property ((mem _).mp z)⟩,?_,fun _ ↦ rfl⟩
  intro z
  obtain ⟨x,hx⟩ := onto z.val
  refine ⟨⟨x,fun h ↦ z.property (hx ▸ (mem x).mpr h)⟩,Subtype.ext hx⟩

open Stacks.Discriminant

/-- The degree of the different of the actual finite morphism on the smooth compactification. -/
@[expose] def CoverCompactification.differentDegree : ℕ :=
  letI : Algebra K Γ((kaehlerDifferent C.fb).subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ ((kaehlerDifferent C.fb).subschemeι ≫ C.q).appTop).hom.toAlgebra
  Module.finrank K Γ((kaehlerDifferent C.fb).subscheme, ⊤)

omit [IsAlgClosed K] irr [IsFinite f] in
include conn in
/-- The finite morphism of the compactification is dominant. -/
theorem CoverCompactification.dominant_of_etale_cover : IsDominant C.fb := by
  obtain ⟨hd,-⟩ := ((genericallyEtale_tfae C.q (projToSpecCoeff K 1) C.fb C.hq).out 4 5 (by rfl) (by rfl)).mp (model_etaleOnOpen j f C)
  exact hd

/-- The degree of the finite extension induced on the function fields. -/
@[expose] def CoverCompactification.coverDegree : ℕ :=
  letI : IsIntegral C.Vb := C.isCurve.toIsVariety.toIsIntegral
  letI : IsDominant C.fb := CoverCompactification.dominant_of_etale_cover j f C
  degreeOver C.fb

private theorem model_constants {Z : Scheme.{0}} (q : Z ⟶ Spec (.of K)) [IsProper q] [IsIntegral Z] :
    IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ q.appTop) := by
  let : Algebra K Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ q.appTop).hom.toAlgebra
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ((Algebra.finrank_eq_one_iff_bijective_algebraMap (F := K) (E := Γ(Z, ⊤))).mp
      (finrank_globalSections_eq_one K q))

omit irr [IsFinite f] in
include conn in
/-- Riemann--Hurwitz with the actual different of the compactified
finite étale cover of the line; no restriction on its ramification. -/
theorem CoverCompactification.riemannHurwitz_line :
    2 * (genus C.q : ℤ) - 2 = -2 * (CoverCompactification.coverDegree j f C : ℤ) +
      (CoverCompactification.differentDegree j f C : ℤ) := by
  have : IsIntegral C.Vb := C.isCurve.toIsVariety.toIsIntegral
  have : IsDominant C.fb := CoverCompactification.dominant_of_etale_cover j f C
  have : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ C.q.appTop) := model_constants C.q
  have : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ (projToSpecCoeff K 1).appTop) :=
    model_constants (projToSpecCoeff K 1)
  have hd := ((genericallyEtale_tfae C.q (projToSpecCoeff K 1) C.fb C.hq).out 4 1 (by rfl) (by rfl)).mp (model_etaleOnOpen j f C)
  have h := two_mul_genus_sub_two_eq_degreeOver_mul_add C.q (projToSpecCoeff K 1) C.fb C.hq hd
  change 2 * (genus C.q : ℤ) - 2 = (2 * (genus (projToSpecCoeff K 1) : ℤ) - 2) *
    (CoverCompactification.coverDegree j f C : ℤ) + (CoverCompactification.differentDegree j f C : ℤ) at h
  rw [Stacks.Curves.genus_projToSpecCoeff_one] at h
  simpa using h

include conn irr in
/-- Riemann–Hurwitz for the connected finite étale cover on its actual smooth compactification.
At two base punctures an upper bound on the degree of the different forces genus zero and
exactly two missing points upstairs. -/
theorem CoverCompactification.genusZero_twoPunctures_of_differentDegree
    (down : Option Unit ≃ punctures K j)
    (bound : CoverCompactification.differentDegree j f C + Nat.card {z : C.Vb // z ∉ Set.range C.j} ≤ 2 * CoverCompactification.coverDegree j f C) :
    genus C.q = 0 ∧ Nat.card {z : C.Vb // z ∉ Set.range C.j} = 2 := by
  have h := CoverCompactification.riemannHurwitz_line j f C
  have : Finite {z : C.Vb // z ∉ Set.range C.j} := C.finite_compl.to_subtype
  obtain ⟨b,hb,-⟩ := CoverCompactification.boundary_surjective j f C
  have hn := Nat.card_le_card_of_surjective b hb
  rw [← Nat.card_congr down] at hn
  have ho : Nat.card (Option Unit) = 2 := by simp [Nat.card_eq_fintype_card]
  rw [ho] at hn
  omega

/-- The genus and boundary computation give the same cartesian finite map and the
rational compactification used by the first compact cohomology of the kernel cover. -/
theorem CoverCompactification.rationalTwoPunctureModel_of_differentDegree
    (down : Option Unit ≃ punctures K j)
    (bound : CoverCompactification.differentDegree j f C + Nat.card {z : C.Vb // z ∉ Set.range C.j} ≤
      2 * CoverCompactification.coverDegree j f C) :
    ∃ (i : V ⟶ binaryProjectiveLine K) (_ : IsOpenImmersion i)
      (φ : binaryProjectiveLine K ⟶ binaryProjectiveLine K) (_ : IsFinite φ),
      IsPullback f i j φ ∧ Nonempty (Option Unit ≃ punctures K i) := by
  classical
  obtain ⟨hg,hb⟩ := CoverCompactification.genusZero_twoPunctures_of_differentDegree j f C down bound
  obtain ⟨m,hm,-⟩ := exists_isIso_projectiveSpaceOver_one_of_genus_eq_zero C.q hg
  let e : C.Vb ≅ binaryProjectiveLine K := asIso m ≪≫ (asIso (projCompare K 1)).symm
  refine ⟨C.j ≫ e.hom,inferInstance,e.inv ≫ C.fb,inferInstance,?_,?_⟩
  · exact C.isPullback.flip.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp)
      (by simp) (by simp)
  · let B := {z : C.Vb // z ∉ Set.range C.j}
    have : Finite B := C.finite_compl.to_subtype
    let := Fintype.ofFinite B
    let t : B ≃ punctures K (C.j ≫ e.hom) := (Scheme.homeoOfIso e).toEquiv.subtypeEquiv (by
      intro z
      change z ∉ Set.range C.j ↔ e.hom z ∉ Set.range (C.j ≫ e.hom)
      constructor
      · intro hz h
        obtain ⟨v,hv⟩ := h
        exact hz ⟨v,(Scheme.homeoOfIso e).injective hv⟩
      · rintro hz ⟨v,rfl⟩
        exact hz ⟨v,rfl⟩)
    have hcard : Fintype.card (Option Unit) = Fintype.card B := by
      rw [← Nat.card_eq_fintype_card (α := B),hb]
      decide
    exact ⟨(Fintype.equivOfCardEq hcard).trans t⟩

end DimensionGrowth.Fourier
