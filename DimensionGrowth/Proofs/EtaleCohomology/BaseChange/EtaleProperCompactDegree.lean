/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.EtaleCurvePuncturedDegree

/-! The degree modulo two, defined without choosing any auxiliary affine
chart. Removing one closed point describes precisely the kernel. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {C V U : Scheme.{0}} [IsIntegral C]
  (f : C ⟶ Spec (.of k)) (dim : topologicalKrullDim C = 1)

include f dim in
theorem openCurve_dimension [LocallyOfFiniteType f] [IsIntegral V] [CompactSpace V] (i : V ⟶ C)
    [IsOpenImmersion i] : topologicalKrullDim V = 1 := by
  have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace f
  have upper := i.isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  obtain ⟨v,_,hv⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := V))
  have hc : IsClosed {i v} := i.closedPoints_subset_preimage_closedPoints hv
  have ne : genericPoint V ≠ v := by
    intro h
    exact closedPoint_ne_curveGeneric ⟨i v,hc⟩ dim ((congrArg i h.symm).trans (genericPoint_eq_of_isOpenImmersion i))
  exact (upper.trans_eq dim).antisymm ((genericPoint_specializes v).one_le_topologicalKrullDim_of_ne ne)

variable [IsNoetherian C] [IsAlgClosed k] [IsProper f] [SmoothOfRelativeDimension 1 f] [NeZero (2 : k)]
  (j : U ⟶ C) [IsOpenImmersion j] [Finite {x : C // x ∉ Set.range j}]

def parityOnQuotient {A : Type} [AddCommGroup A] (d : A →+ ℤ) :
    (A ⧸ (nsmulAddMonoidHom (α := A) 2).range) →+ ZMod 2 :=
  QuotientAddGroup.lift _ ((Int.castRingHom (ZMod 2)).toAddMonoidHom.comp d) (by
    rintro _ ⟨a,rfl⟩
    change (d (2 • a) : ZMod 2) = 0
    simp [map_nsmul, show (2 : ZMod 2) = 0 by decide])

def parityViaEquiv {A T : Type} [AddCommGroup A] [AddCommGroup T] (d : A →+ ℤ)
    (e : T ≃+ (A ⧸ (nsmulAddMonoidHom (α := A) 2).range)) : T →+ ZMod 2 :=
  (parityOnQuotient d).comp e.toAddMonoidHom

/-- The intrinsic degree of a compact cohomology class. It agrees on every
Cartier divisor with the sum of the ordinary orders modulo two. -/
def properCompactModTwoDegree : compactCohomology j (constantModTwoModule U) 2 →+ ZMod 2 :=
  parityViaEquiv (smoothProperEtalePicardDegree f dim)
    ((compactModTwoComparison k j f).trans (geometricCurveModTwoPicard f dim))

theorem properCompactModTwoDegree_chern (z : Sheaf.H.{0} (etaleUnits C) 1) :
    properCompactModTwoDegree f dim j
      ((compactModTwoComparison k j f).symm (modTwoChernClass C (twoUnit_of_base f) z)) =
        (smoothProperEtalePicardDegree f dim z : ZMod 2) := by
  simp only [properCompactModTwoDegree, parityViaEquiv, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.trans_apply, AddEquiv.apply_symm_apply, geometricCurveModTwoPicard_chern]
  rfl

/-- Surjectivity of the compact degree needs no divisibility of the Picard kernel. -/
theorem properCompactModTwoDegree_surjective : Function.Surjective (properCompactModTwoDegree f dim j) := by
  intro a
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective (n := 2) a
  obtain ⟨z,hz⟩ := smoothProperEtalePicardDegree_surjective f dim n
  exact ⟨_,(properCompactModTwoDegree_chern f dim j z).trans (congrArg (Int.cast : ℤ → ZMod 2) hz)⟩

/-- The open complement of a single closed point in the chosen compactification. -/
def curvePuncture (o : closedPoints C) : C.Opens := ⟨{o.val}ᶜ,o.property.isOpen_compl⟩

/-- Split off degree with only a choice of closed point. The other summand
is ordinary H² on its complement, which is geometrically a curve. -/
def properCompactDegreeAtPoint (o : closedPoints C) :
    compactCohomology j (constantModTwoModule U) 2 ≃+
      Sheaf.H.{0} (constantModTwoAbelian (curvePuncture o)) 2 × ZMod 2 := by
  let V := curvePuncture o
  have : Nonempty V := ⟨⟨genericPoint C,(closedPoint_ne_curveGeneric o dim).symm⟩⟩
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian V.ι
  have : NoetherianSpace V := V.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have : CompactSpace V := NoetherianSpace.compactSpace _
  have : IsNoetherian V := {}
  apply properCompactDegreeSplitting f dim j V.ι o _ (openCurve_dimension f dim V.ι)
  intro x
  rw [Scheme.Opens.range_ι]
  rfl

end DimensionGrowth.EtaleCompactSections
