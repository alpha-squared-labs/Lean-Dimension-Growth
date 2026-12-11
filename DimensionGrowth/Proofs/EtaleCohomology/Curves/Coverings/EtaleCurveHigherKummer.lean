/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleClosedStalkCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleTwoPowerConstantVanishing

/-! Higher Kummer cohomology on a geometric integral curve. In degrees
three and four the only remaining conditions concern multiplication by two
on the cohomology of generic units pushed forward to the curve. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EtaleCompactSections
variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [CompactSpace C]
  (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f] (dim : topologicalKrullDim C = 1)

abbrev genericUnitsCohomology (C : Scheme.{0}) [IsIntegral C] (n : ℕ) :=
  Sheaf.H.{0} (etaleCartierSequence C).X₂ n

/-- In degrees at least two, restriction from regular units to the direct
image of generic units is an isomorphism on the original curve. -/
def geometricCurve_higherUnitsEquiv (n : ℕ) :
    Sheaf.H.{0} (etaleUnits C) (n+2) ≃+ genericUnitsCohomology C (n+2) := by
  let D := etaleCartierSequence C
  let h := etaleCartierSequence_shortExact C
  have zero (i : ℕ) : Subsingleton (Sheaf.H.{0} D.X₃ (i+1)) :=
    geometricCurveClosedStalks_positive f dim.le _ (etaleCartier_genericStalk_isZero C) i
  refine AddEquiv.ofBijective (Sheaf.H.map D.f (n+2)) ⟨(injective_iff_map_eq_zero _).2 ?_,?_⟩
  · intro a ha
    obtain ⟨b,rfl⟩ := (Sheaf.H.exact_δ_map h (n+1) (n+2) rfl a).1 ha
    exact ((congrArg (Sheaf.H.δ h (n+1) (n+2) rfl) ((zero n).elim b 0)).trans (map_zero _))
  · intro b
    exact (Sheaf.H.exact_map_map h (n+2) b).1 ((zero (n+1)).elim _ 0)

/-- Kummer exactness in consecutive degrees, with both necessary and
sufficient conditions on the multiplication map. -/
theorem smallKummer_succ_subsingleton_iff (S : Scheme.{0}) (m : ℕ) (pos : 0 < m)
    (unit : IsUnit (m : Γ(S,⊤))) (n : ℕ) :
    Subsingleton (Sheaf.H.{0} (etaleRoots S m) (n+1)) ↔
    Function.Surjective (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits S) n) m) ∧
    Function.Injective (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits S) (n+1)) m) := by
  let L := smallKummerComplex S m
  let seq := smallKummer_shortExact S m pos unit
  constructor
  · intro hz
    refine ⟨fun x ↦ (smallKummer_boundary_zero_iff S m pos unit n x).1 (hz.elim _ 0),
      (injective_iff_map_eq_zero _).2 ?_⟩
    intro x hx
    obtain ⟨y,rfl⟩ := (Sheaf.H.exact_map_map seq (n+1) x).1 ((smallKummer_power_cohomology S m _ x).trans hx)
    rw [hz.elim y 0,map_zero]
  · rintro ⟨sur,inj⟩
    apply subsingleton_of_forall_eq 0
    intro x
    let y := Sheaf.H.map L.f (n+1) x
    have hy : y = 0 := inj ((smallKummer_power_cohomology S m _ y).symm.trans
      (((Sheaf.H.exact_map_map seq _ y).2 ⟨x,rfl⟩).trans (map_zero _).symm))
    obtain ⟨b,rfl⟩ := (Sheaf.H.exact_δ_map seq n (n+1) rfl x).1 hy
    exact (smallKummer_boundary_zero_iff S m pos unit n b).2 (sur b)

private theorem transport_nsmul {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) (r : ℕ) :
    (Function.Surjective (nsmulAddMonoidHom (α := M) r) ↔
      Function.Surjective (nsmulAddMonoidHom (α := N) r)) ∧
    (Function.Injective (nsmulAddMonoidHom (α := M) r) ↔
      Function.Injective (nsmulAddMonoidHom (α := N) r)) := by
  have sur {M N : Type} [AddCommGroup M] [AddCommGroup N] (a : M ≃+ N)
      (h : Function.Surjective (nsmulAddMonoidHom (α := M) r)) :
      Function.Surjective (nsmulAddMonoidHom (α := N) r) := by
    intro y
    obtain ⟨x,hx⟩ := h (a.symm y)
    exact ⟨a x,(map_nsmul a r x).symm.trans ((congrArg a hx).trans (a.apply_symm_apply y))⟩
  have inj {M N : Type} [AddCommGroup M] [AddCommGroup N] (a : M ≃+ N)
      (h : Function.Injective (nsmulAddMonoidHom (α := M) r)) :
      Function.Injective (nsmulAddMonoidHom (α := N) r) := by
    intro x y eq
    apply a.symm.injective
    exact h ((map_nsmul a.symm r x).symm.trans ((congrArg a.symm eq).trans (map_nsmul a.symm r y)))
  exact ⟨⟨sur e,sur e.symm⟩,⟨inj e,inj e.symm⟩⟩

include f dim in
/-- On a geometric integral curve, the simultaneous mod-two vanishing
needed in degrees three and four is equivalent to unique divisibility
by two in degree three and absence of two-torsion in degree four of
the direct image of generic units. -/
theorem geometricCurve_modTwo_three_four_iff (two : IsUnit (2 : Γ(C,⊤))) :
    (Subsingleton (ordinaryTwoPowerCohomology C 1 3) ∧ Subsingleton (ordinaryTwoPowerCohomology C 1 4)) ↔
    Function.Bijective (nsmulAddMonoidHom (α := genericUnitsCohomology C 3) 2) ∧
    Function.Injective (nsmulAddMonoidHom (α := genericUnitsCohomology C 4) 2) := by
  have hz := geometricCurve_units_H2 f dim
  have s : Function.Surjective (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits C) 2) 2) :=
    fun x ↦ ⟨0,hz.elim _ _⟩
  have comp (n : ℕ) : Subsingleton (ordinaryTwoPowerCohomology C 1 n) ↔
      Subsingleton (Sheaf.H.{0} (etaleRoots C 2) n) := by
    let e := ((Sheaf.functorH.{0} C.smallEtaleTopology n).mapIso (etaleModTwoRootsIso C two)).addCommGroupIsoToAddEquiv
    unfold ordinaryTwoPowerCohomology
    rw [pow_one]
    exact ⟨fun h ↦ ⟨fun a b ↦ e.symm.injective (h.elim _ _)⟩,
      fun h ↦ ⟨fun a b ↦ e.injective (h.elim _ _)⟩⟩
  rw [comp,comp,smallKummer_succ_subsingleton_iff C 2 (by decide) two 2,
    smallKummer_succ_subsingleton_iff C 2 (by decide) two 3]
  have h₃ := transport_nsmul (geometricCurve_higherUnitsEquiv f dim 1) 2
  have h₄ := transport_nsmul (geometricCurve_higherUnitsEquiv f dim 2) 2
  exact ⟨fun h ↦ ⟨⟨h₃.2.mp h.1.2,h₃.1.mp h.2.1⟩,h₄.2.mp h.2.2⟩,
    fun h ↦ ⟨⟨s,h₃.2.mpr h.1.1⟩,h₃.1.mpr h.1.2,h₄.2.mpr h.2⟩⟩

end DimensionGrowth.EtaleCompactSections
