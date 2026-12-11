/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleBaseChangeStalkCoherence
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteDirectImageGermDetection
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperDirectImageBoundary
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFinitePunctureLocalization
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteDirectImageExact

/-! Cohomology of a module sheaf supported on a closed subscheme, on the
actual small étale site. The closed subscheme can have positive dimension. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EtaleCompactSections
open EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
local notation "M" => ModuleCat.{0} R
local notation "adj" => smallEtaleModuleAdjunction i R
local notation "pb" => arithmeticPullback i M
local notation "pf" => push i R

/-- The unit for a closed immersion is an isomorphism over the closed
subscheme, on the stalk over each algebraically closed field. -/
theorem closedSupport_unitAtImage (F : Sheaf X.smallEtaleTopology M)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Z) :
    IsIso ((Scheme.pointSmallEtale (s ≫ i)).sheafFiber.map ((adj).unit.app F)) := by
  let t := s ≫ i
  let P := Scheme.pointSmallEtale t
  let Q := Scheme.pointSmallEtale s
  let H := (pb).obj F
  let g := directImageGerm i s t rfl H
  let u := (P.sheafFiber (A := M)).map ((adj).unit.app F)
  let E := arithmeticPointStalkIso (A := M) s i t rfl
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    apply Deligne.properDirectImageGerm_detects i t H z
    intro v hv
    have same : v = s := (cancel_mono i).mp hv
    subst v
    exact hz
  have w : u ≫ g = E.inv.app F := by
    dsimp only [g,u]
    rw [directImageGerm_eq_counit,← Category.assoc]
    change (P.sheafFiber.map ((adj).unit.app F) ≫ E.inv.app _) ≫ Q.sheafFiber.map _ = _
    rw [E.inv.naturality ((adj).unit.app F)]
    simp only [Functor.comp_map,Category.assoc]
    change E.inv.app F ≫ Q.sheafFiber.map ((pb).map ((adj).unit.app F)) ≫
      Q.sheafFiber.map ((adj).counit.app ((pb).obj F)) = E.inv.app F
    rw [← Q.sheafFiber.map_comp, (adj).left_triangle_components, Q.sheafFiber.map_id]
    exact Category.comp_id (E.inv.app F)
  have iso : IsIso (u ≫ g) := w ▸ inferInstance
  have bij := (ConcreteCategory.isIso_iff_bijective (u ≫ g)).mp iso
  apply (ConcreteCategory.isIso_iff_bijective u).mpr
  refine ⟨Function.Injective.of_comp (f := g) bij.injective,fun z ↦ ?_⟩
  obtain ⟨a,ha⟩ := bij.surjective (g z)
  exact ⟨a,inj ha⟩

private structure ClosedSupportPoint (S : Scheme.{0}) where
  K : Type
  [field : Field K]
  [sep : IsSepClosed K]
  point : Spec (.of K) ⟶ S

attribute [local instance] ClosedSupportPoint.field ClosedSupportPoint.sep

/-- The actual adjunction identifies a sheaf supported on a closed subscheme
with the direct image of its restriction. -/
theorem closedSupport_unitIso (F : Sheaf X.smallEtaleTopology M)
    (outside : ∀ x : X, x ∉ Set.range i → IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj F)) :
    IsIso ((adj).unit.app F) := by
  let u := (adj).unit.app F
  let Good := {z : ClosedSupportPoint X // IsIso ((Scheme.pointSmallEtale z.point).sheafFiber.map u)}
  let q (z : Good) := z.val.point
  have cover : ⋃ z, Set.range (q z) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases on : x ∈ Set.range i
    · obtain ⟨a,rfl⟩ := on
      let Ω := AlgebraicClosure (Z.residueField a)
      let s := (Scheme.SpecToEquivOfField Ω Z).symm ⟨a,CommRingCat.ofHom (algebraMap (Z.residueField a) Ω)⟩
      let z : ClosedSupportPoint X := { K := Ω, point := s ≫ i }
      exact Set.mem_iUnion.mpr ⟨⟨z,closedSupport_unitAtImage i F s⟩,default,by
        change i (s default) = i a
        simp [s]⟩
    · let z : ClosedSupportPoint X := { K := SeparableClosure (X.residueField x), point := geometricPoint x }
      have target := properDirectImage_zeroStalk i ((pb).obj F) x (fun a eq ↦ (on ⟨a,eq⟩).elim)
      have iso := (outside x on).isIso target ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.map u)
      exact Set.mem_iUnion.mpr ⟨⟨z,iso⟩,default,geometricPoint_image x⟩
  apply (((Scheme.isConservative_pointSmallEtale q cover).jointlyReflectIsomorphisms M).isIso_iff u).mpr
  rintro ⟨_,⟨z⟩⟩
  exact z.property

/-- All degrees are computed on the supporting closed subscheme. -/
def closedSupport_cohomology (F : Sheaf X.smallEtaleTopology M)
    (outside : ∀ x : X, x ∉ Set.range i → IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj F))
    (d : ℕ) : Sheaf.H.{0} (underlyingAbelian F) d ≃+ Sheaf.H.{0} (underlyingAbelian ((pb).obj F)) d := by
  have := closedSupport_unitIso i F outside
  let H := sheafCompose X.smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} X.smallEtaleTopology d
  exact (H.mapIso (asIso ((adj).unit.app F))).addCommGroupIsoToAddEquiv.trans
    (finiteDirectImageCohomology i (finite_coverLiftNeighborhoods i) (underlyingAbelian ((pb).obj F)) d)

end DimensionGrowth.EtaleCompactSections
