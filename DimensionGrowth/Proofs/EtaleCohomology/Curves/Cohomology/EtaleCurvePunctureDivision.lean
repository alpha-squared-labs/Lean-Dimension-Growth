/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperCompactDegree

/-! The cohomology of a puncture vanishes exactly when the degree-zero
Weil classes of the complete geometric curve are divisible by two. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
open DivisorMoving

/-- A homomorphism on a group of order two is injective as soon as it
has one nonzero value. -/
theorem injective_of_nonzero_modTwo {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (degree : A ≃+ ZMod 2) (t : A →+ B) (nonzero : ∃ x, t x ≠ 0) : Function.Injective t := by
  obtain ⟨y,hy⟩ := nonzero
  have ey : degree y ≠ 0 := by
    intro h
    exact hy (by rw [degree.injective (h.trans (map_zero degree).symm), map_zero])
  have one (a : ZMod 2) (ha : a ≠ 0) : a = 1 := by revert a; decide
  apply (injective_iff_map_eq_zero t).mpr
  intro x hx
  by_contra h
  have ex : degree x ≠ 0 := fun he ↦ h (degree.injective (he.trans (map_zero degree).symm))
  have same := degree.injective ((one _ ey).trans (one _ ex).symm)
  exact hy (by rwa [same])


private theorem subsingleton_modTwo_iff {A : Type*} [AddCommGroup A] :
    Subsingleton (A ⧸ (nsmulAddMonoidHom (α := A) 2).range) ↔ ∀ z : A, ∃ w, (2:ℕ) • w = z := by
  constructor
  · intro h z
    exact (QuotientAddGroup.eq_zero_iff _).mp (h.elim (QuotientAddGroup.mk z) 0)
  · intro sur
    rw [AddMonoidHom.range_eq_top.mpr (show Function.Surjective (nsmulAddMonoidHom (α := A) 2) from sur)]
    exact QuotientAddGroup.subsingleton_quotient_top

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]
  {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C] (f : C ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] (dim : topologicalKrullDim C = 1)
  (o : closedPoints C)
local notation "pr" => ordinaryClosedPrincipalDivisor C dim
local notation "W" => WeilDivisor (closedPoints C)

include f in
/-- One puncture suffices to test the divisibility statement with the
actual function-field principal divisor. The criterion is independent of
the chosen closed point. -/
theorem puncture_H2_iff_degreeZeroDivision :
    Subsingleton (Sheaf.H.{0} (constantModTwoAbelian (curvePuncture o)) 2) ↔
      ∀ D : W, WeilDivisor.degree D = 0 → ∃ (E : W) (a : Additive C.functionFieldˣ), D = 2 • E + pr a := by
  let V := curvePuncture o
  have : Nonempty V := ⟨⟨genericPoint C,(closedPoint_ne_curveGeneric o dim).symm⟩⟩
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian V.ι
  have : NoetherianSpace V := V.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have : CompactSpace V := NoetherianSpace.compactSpace _
  have : IsNoetherian V := {}
  have dimV := openCurve_dimension f dim V.ι
  have off (x : C) : x ∈ Set.range V.ι ↔ x ≠ o.val := by rw [Scheme.Opens.range_ι]; rfl
  have principal := properCurve_principalDivisor_degree f dim (fun x ↦ smoothCartier_closedPointDVR f x.val x.property)
  let P := degreeZeroPrincipal (pr) principal
  let Q := QuotientAddGroup.mk' P.range
  let c := degreeZeroWeilPuncturedEtalePicard f V.ι o off dim dimV principal
  let z := geometricCurveModTwoPicard (V.ι ≫ f) dimV
  constructor
  · intro van D hd
    have hz : Subsingleton (Sheaf.H.{0} (etaleUnits V) 1 ⧸ (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits V) 1) 2).range) := z.symm.injective.subsingleton
    let d : WeilDivisor.degreeZeroSubgroup (closedPoints C) := ⟨D,hd⟩
    obtain ⟨t,ht⟩ := subsingleton_modTwo_iff.mp hz (c (Q d))
    obtain ⟨u,hu⟩ := QuotientAddGroup.mk'_surjective P.range (c.symm t)
    have eq : Q (d - 2 • u) = 0 := by
      rw [map_sub,map_nsmul,hu,sub_eq_zero,← map_nsmul,ht,c.symm_apply_apply]
    obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp eq
    refine ⟨u.val,a,?_⟩
    have hh : pr a = D - 2 • u.val := congrArg Subtype.val ha
    rw [hh]; abel
  · intro div
    suffices Subsingleton (Sheaf.H.{0} (etaleUnits V) 1 ⧸ (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits V) 1) 2).range) from z.injective.subsingleton
    apply subsingleton_modTwo_iff.mpr
    intro x
    obtain ⟨d,hd⟩ := QuotientAddGroup.mk'_surjective P.range (c.symm x)
    obtain ⟨E,a,eq⟩ := div d.val d.property
    have deg : WeilDivisor.degree E = 0 := by
      have h := congrArg WeilDivisor.degree eq
      rw [d.property,map_add,map_nsmul,principal,add_zero,two_nsmul] at h
      omega
    let u : WeilDivisor.degreeZeroSubgroup (closedPoints C) := ⟨E,deg⟩
    have lifted : d = 2 • u + P a := Subtype.ext eq
    have kills : Q (P a) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩
    refine ⟨c (Q u),?_⟩
    have val : c (Q d) = x := (congrArg c hd).trans (c.apply_symm_apply x)
    rw [← val,lifted,map_add,map_nsmul,kills,add_zero,map_nsmul]

end DimensionGrowth.EtaleCompactSections
