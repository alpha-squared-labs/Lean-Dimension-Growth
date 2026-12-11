/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperCompactDegree
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Divisors.CurveCofiniteAbel

/-! Moving compact mod-two classes away from a prescribed finite set.
For a compactifying normalization all degree comparisons can therefore
be tested at closed points of the original étale cover. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2 : k)]
  {C U : Scheme.{0}} [IsIntegral C] [IsNoetherian C] (f : C ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] (dim : topologicalKrullDim C = 1)
  (j : U ⟶ C) [IsOpenImmersion j] [Finite {x : C // x ∉ Set.range j}]
local notation "W" => WeilDivisor (closedPoints C)
local notation "Hc" => compactCohomology j (constantModTwoModule U) 2
local notation "pr" => ordinaryClosedPrincipalDivisor C dim

include dim in
omit [SmoothOfRelativeDimension 1 f] in
/-- Every compact class on the finitely punctured curve is represented by
the Kummer class of an actual Cartier divisor on its compactification. -/
theorem properCompact_exists_cartier (x : compactCohomology j (constantModTwoModule U) 2) :
    ∃ d : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0, (compactModTwoComparison k j f).symm
      (modTwoChernClass C (twoUnit_of_base f) (Sheaf.H.δ (etaleCartierSequence_shortExact C) 0 1 rfl d)) = x := by
  let c := compactModTwoComparison k j f
  let p := geometricCurveModTwoPicard f dim
  obtain ⟨z,hz⟩ := Quotient.exists_rep (p (c x))
  obtain ⟨d,hd⟩ := Quotient.exists_rep ((etaleCartierPicardEquiv C).symm z)
  have dz : Sheaf.H.δ (etaleCartierSequence_shortExact C) 0 1 rfl d = z := by
    rw [← etaleCartierPicardEquiv_mk]
    exact (congrArg (etaleCartierPicardEquiv C) hd).trans ((etaleCartierPicardEquiv C).apply_symm_apply z)
  refine ⟨d, c.symm_apply_eq.mpr (p.injective ?_)⟩
  rw [dz,geometricCurveModTwoPicard_chern]
  exact hz

/-- The projection to parity at any chosen puncture is the intrinsic
degree on all compact classes. -/
theorem properCompactDegreeAtPoint_snd (o : closedPoints C) (x : compactCohomology j (constantModTwoModule U) 2) :
    (properCompactDegreeAtPoint f dim j o x).2 = properCompactModTwoDegree f dim j x := by
  obtain ⟨d,rfl⟩ := properCompact_exists_cartier f dim j x
  rw [properCompactModTwoDegree_chern,smoothProperEtalePicardDegree_class]
  let V := curvePuncture o
  have : Nonempty V := ⟨⟨genericPoint C,(closedPoint_ne_curveGeneric o dim).symm⟩⟩
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian V.ι
  have : NoetherianSpace V := V.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have : CompactSpace V := NoetherianSpace.compactSpace _
  have : IsNoetherian V := {}
  unfold properCompactDegreeAtPoint
  apply properCompactDegreeSplitting_divisor

/-- Degree detects compact classes exactly when the chosen one-point
complement has vanishing ordinary second cohomology. -/
theorem properCompactDegree_injective_iff (o : closedPoints C) :
    Function.Injective (properCompactModTwoDegree f dim j) ↔
      Subsingleton (Sheaf.H.{0} (constantModTwoAbelian (curvePuncture o)) 2) := by
  let s := properCompactDegreeAtPoint f dim j o
  constructor
  · intro h
    constructor
    intro a b
    have eq : s.symm (a,0) = s.symm (b,0) := by
      apply h
      rw [← properCompactDegreeAtPoint_snd f dim j o, ← properCompactDegreeAtPoint_snd f dim j o]
      change (s (s.symm (a,0))).2 = (s (s.symm (b,0))).2
      rw [s.apply_symm_apply,s.apply_symm_apply]
    exact congrArg Prod.fst (s.symm.injective eq)
  · intro h x y eq
    apply s.injective
    exact Prod.ext (h.elim _ _) (by simpa only [s,properCompactDegreeAtPoint_snd] using eq)

/-- The class of an ordinary Weil divisor in compact cohomology, using
the small étale Cartier comparison and the Kummer boundary. -/
def compactWeilClass : W →+ Hc :=
  (compactModTwoComparison k j f).symm.toAddMonoidHom.comp ((modTwoChernClass C (twoUnit_of_base f)).comp
    ((smoothCurveWeilClassEtalePicard f dim).toAddMonoidHom.comp (QuotientAddGroup.mk' (pr).range)))

theorem compactWeilClass_cartier (d : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0) :
    compactWeilClass f dim j (smoothCurveCartierWeilEquiv f dim d) = (compactModTwoComparison k j f).symm
      (modTwoChernClass C (twoUnit_of_base f) (Sheaf.H.δ (etaleCartierSequence_shortExact C) 0 1 rfl d)) := by
  simp only [compactWeilClass,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    QuotientAddGroup.mk'_apply,smoothCurveWeilClassEtalePicard_divisor]

theorem compactWeilClass_degree (D : W) :
    properCompactModTwoDegree f dim j (compactWeilClass f dim j D) = (WeilDivisor.degree D : ZMod 2) := by
  obtain ⟨d,rfl⟩ := (smoothCurveCartierWeilEquiv f dim).surjective D
  rw [compactWeilClass_cartier,properCompactModTwoDegree_chern,smoothProperEtalePicardDegree_class]

theorem compactWeilClass_principal (a : Additive C.functionFieldˣ) : compactWeilClass f dim j (pr a) = 0 := by
  have eq : QuotientAddGroup.mk' (pr).range (pr a) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩
  simp only [compactWeilClass, AddMonoidHom.comp_apply,eq,map_zero]

/-- A representative avoiding every point in a prescribed finite set.
In particular one may remove all ramified fibres from its support. -/
theorem compactWeilClass_move (s : Finset (closedPoints C)) (z : Hc) :
    ∃ D : W, Disjoint D.support s ∧ compactWeilClass f dim j D = z := by
  obtain ⟨d,rfl⟩ := properCompact_exists_cartier f dim j z
  let E := smoothCurveCartierWeilEquiv f dim d
  obtain ⟨a,ha⟩ := ordinaryClosedDivisor_move f dim E s
  exact ⟨_,ha,by rw [map_add,compactWeilClass_principal,add_zero]; exact compactWeilClass_cartier f dim j d⟩

/-- Two maps out of compact second cohomology agree if they agree on
each point class outside a finite set. -/
theorem compactHom_ext_of_pointClasses {A : Type*} [AddCommGroup A] (a b : Hc →+ A)
    (s : Finset (closedPoints C)) (eq : ∀ x ∉ s,
      a (compactWeilClass f dim j (WeilDivisor.ofPoint x)) = b (compactWeilClass f dim j (WeilDivisor.ofPoint x))) :
    a = b := by
  classical
  ext z
  obtain ⟨D,avoid,rfl⟩ := compactWeilClass_move f dim j s z
  have hd : ∑ x ∈ D.support, D x • WeilDivisor.ofPoint x = D := by
    simpa only [Finsupp.sum, ← WeilDivisor.single_eq_zsmul_ofPoint] using (Finsupp.sum_single D)
  let cycle := compactWeilClass f dim j
  change a (cycle D) = b (cycle D)
  rw [← hd, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  simp only [map_zsmul]
  exact congrArg (D x • ·) (eq x (Finset.disjoint_left.mp avoid hx))

/-- Checking degree one on the actual points of the open already
identifies a candidate trace with the intrinsic compact degree. -/
theorem compactDegree_eq_of_interiorPoints (t : Hc →+ ZMod 2)
    (one : ∀ x : closedPoints C, x.val ∈ Set.range j →
      t (compactWeilClass f dim j (WeilDivisor.ofPoint x)) = 1) :
    t = properCompactModTwoDegree f dim j := by
  classical
  have fin : (Set.range j)ᶜ.Finite := Set.finite_coe_iff.mp inferInstance
  let bad := (fin.preimage (f := fun x : closedPoints C ↦ x.val) Subtype.val_injective.injOn).toFinset
  apply compactHom_ext_of_pointClasses f dim j t _ bad
  intro x hx
  rw [compactWeilClass_degree,WeilDivisor.degree_ofPoint,Int.cast_one]
  exact one x (by simpa [bad] using hx)

end DimensionGrowth.EtaleCompactSections
