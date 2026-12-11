/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternarySurfaceFibreConic
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointBaseRays
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineSurfaceFibre
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.DivisorialCubicSections
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineShiftRanks
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Nullstellensatz

/-! At a large nonzero level the projected outputs are proportional
on a hyperplane. If the projective base is a line with a finite
complement, this hyperplane contains the base line and no exterior
base point. Its common quadratic restriction is a double line. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] [IsAlgClosed k] {f : ℕ}

private theorem ternaryCut (Q : Poly k 3) (zero : eval 0 Q=0) :
    (3:WithBot ℕ∞)≤affineDim {x | eval x Q=0}+1 := by
  let I := vanishingIdeal k ({0} : Set (Vec k 3))
  obtain ⟨P,prime,_,cuts,lower⟩ := successiveCuts_dimension I [Q]
    (by simpa only [List.mem_singleton,forall_eq] using (show Q∈I from (mem_vanishingIdeal_singleton_iff ..).mpr zero))
    ⊥ Ideal.isPrime_bot bot_le
  have sub : zeroLocus k P⊆{x | eval x Q=0} := fun x hx ↦ hx Q (cuts Q List.mem_cons_self)
  have dim : affineDim (zeroLocus k P)=ringKrullDim (Poly k 3 ⧸ P) := by
    rw [affineDim,IsPrime.vanishingIdeal_zeroLocus]
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin,←dim] at lower
  exact lower.trans (by simpa using add_le_add_left (affineDim_mono sub) (1:WithBot ℕ∞))

/-- A ternary quadratic section of the zero level in a three-space
cannot be covered by the finitely many exterior rays and a proper
subspace of the marked base line. -/
theorem contractedPlane_containsLine (M : NormalForms k 4 f) (U : Submodule k (Vec k 4))
    (two : finrank k U=2) (fin : (M.base \ linearPoints U).Finite)
    (J : Vec k 3 →ₗ[k] Vec k 4) (inj : Function.Injective J) (Q : Poly k 3) (zero : eval 0 Q=0)
    (roots : ∀ x,eval x Q=0 → M.mapValue (J x)=0) : U≤J.range := by
  by_contra miss
  have strict : U ⊓ J.range < U := lt_of_le_of_ne inf_le_left fun eq ↦ miss (eq ▸ inf_le_right)
  have dim := Submodule.finrank_lt_finrank_of_lt strict
  rw [two] at dim
  let V : Submodule k (Vec k 4) := U ⊓ J.range
  have first : dimAtMost (V:Set (Vec k 4)) (1:ℕ) := by
    apply dimAtMost_of_affineDim_le
    rw [subspace_affineDim]
    exact_mod_cast (show finrank k V≤1 by dsimp [V];omega)
  let S := (V:Set (Vec k 4)) ∪ {x | x∉U ∧ M.mapValue x=0}
  have cap : affineDim S≤1 := affineDim_le_of_dimAtMost (d:=1) (dimAtMost_union first (retainedZeroDimension M U fin))
  obtain ⟨T,left⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have lower := linearImage_dimension_le S {x | eval x Q=0} J T (fun x hx ↦ by
    by_cases on : J x∈U
    · exact Or.inl ⟨on,⟨x,rfl⟩⟩
    · exact Or.inr ⟨on,roots x hx⟩) (fun x _ ↦ DFunLike.congr_fun left x)
  exact (by decide : ¬(3:WithBot ℕ∞)≤1+1) ((ternaryCut Q zero).trans (add_le_add_left (lower.trans cap) 1))

/-- The image of the differential along the base plane at an exterior
point has dimension two. Proportionality of every value on the contracted
hyperplane would force it into the image line. -/
theorem contractedPlane_noExterior [NeZero (2:k)] (M : NormalForms k 4 f) (U H : Submodule k (Vec k 4))
    (two : finrank k U=2) (line : linearPoints U⊆M.base) (fin : (M.base \ linearPoints U).Finite)
    (sub : U≤H) (y : Vec k f) (ny : y≠0) (values : ∀ x∈H,M.mapValue x∈k ∙ y)
    {p : Vec k 4} (inside : p∈H) (zero : M.mapValue p=0) : p∈U := by
  by_contra outside
  let A := (jacobian M.outputs p).mulVecLin.comp U.subtype
  have inj := lineAndPoints_isolatedDifferential M U two line fin outside zero
  have inc : A.range≤k ∙ y := by
    rintro _ ⟨u,rfl⟩
    have h := values (p+u.val) (H.add_mem inside (sub u.property))
    change (jacobian M.outputs p).mulVecLin u.val∈k ∙ y
    simpa only [M.value_add_on_base p u.val (quaternaryBaseLine_values M U line _ u.property),zero,zero_add] using h
  have cap := Submodule.finrank_mono inc
  rw [LinearMap.finrank_range_of_inj inj,two,finrank_span_singleton ny] at cap
  omega

/-- The same contracted hyperplane handles both base types and its
restriction has the actual nonzero fibre vector as its output direction. -/
theorem contractedPlane_of_surface [NeZero (2:k)] (M : NormalForms k 4 f) (many : 3≤f)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (line : linearPoints U⊆M.base)
    (fin : (M.base \ linearPoints U).Finite) (y : Vec k f) (ny : y≠0) (surface : 2≤affineDim (M.fiber y)) :
    ∃ (J : Vec k 3 →ₗ[k] Vec k 4) (v : Vec k 3) (s : k),Function.Injective J ∧ U≤J.range ∧
      v≠0 ∧ s≠0 ∧ (∀ x,M.mapValue (J x)=(s*(v ⬝ᵥ x)^2) • y) ∧
      ∀ x,J x∈U ↔ v ⬝ᵥ x=0 := by
  obtain ⟨i,J,hi,inj,rel⟩ := quaternarySurfaceFibre_proportionalPlane_of_three many M y ny surface
  let Q := linearPullback J (M.outputs i)
  have hom := homogeneous_linearPullback J (M.quadratic i)
  have zero : eval 0 Q=0 := by rw [eval_zero];exact hom.coeff_eq_zero (d:=0) (by simp)
  have form (x) : M.mapValue (J x)=(eval x Q / y i) • y := by
    funext j
    have h := rel j x
    change y i*eval (J x) (M.outputs j)=y j*eval x Q at h
    change eval (J x) (M.outputs j)=eval x Q/y i*y j
    field_simp [hi]
    linear_combination h
  have roots (x) (z : eval x Q=0) : M.mapValue (J x)=0 := by rw [form,z,zero_div,zero_smul]
  have sub := contractedPlane_containsLine M U two fin J inj Q zero roots
  have only (x) (z : eval x Q=0) : J x∈U :=
    contractedPlane_noExterior M U J.range two line fin sub y ny
      (by rintro _ ⟨w,rfl⟩;exact Submodule.mem_span_singleton.mpr ⟨_,(form w).symm⟩) ⟨x,rfl⟩ (roots x z)
  have proper : U.comap J≠⊤ := by
    intro full
    have inside : J.range≤U := by rintro _ ⟨x,rfl⟩;exact (show x∈U.comap J from full ▸ Submodule.mem_top)
    have cap := Submodule.finrank_mono inside
    rw [LinearMap.finrank_range_of_inj inj,finrank_fin_fun,two] at cap
    omega
  obtain ⟨v,c,nv,nc,square⟩ := ternaryQuadric_square_of_zeros hom _ proper only
  refine ⟨J,v,c/y i,inj,sub,nv,div_ne_zero nc hi,fun x ↦ ?_,fun x ↦ ?_⟩
  · rw [form,square x]
    congr 1
    ring
  constructor
  · intro h
    have z := congrFun (quaternaryBaseLine_values M U line _ h) i
    change eval (J x) (M.outputs i)=0 at z
    have val := (eval_linearPullback J x (M.outputs i)).trans z
    change eval x Q=0 at val
    rw [square x,mul_eq_zero] at val
    exact (sq_eq_zero_iff).mp (val.resolve_left nc)
  · intro z
    exact only x (by rw [square x,z];simp)

end DimensionGrowth.LinePoint
