/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricCurveBrauer
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierOpenOrder
public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
import Mathlib.Data.Finsupp.ToDFinsupp

/-! From the local orders on the closed Cartier stalks to the global
Kummer degree. Halving differences with a single fixed point suffices. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections

/-- In a divisor group, the degree-zero parity criterion modulo a subgroup of
principal divisors follows by checking the differences with a fixed point. -/
theorem weilDegreeZero_parity {X G D : Type*} [AddCommGroup G] [AddCommGroup D]
    (e : D ≃+ WeilDivisor X) (princ : G →+ D) (o : X)
    (pairs : ∀ x, ∃ (b : D) (a : G), e.symm (WeilDivisor.pointDifference x o) = 2 • b + princ a)
    (z : D) (hz : WeilDivisor.degree (e z) = 0) : ∃ (b : D) (a : G), z = 2 • b + princ a := by
  let R := (nsmulAddMonoidHom (α := D) 2).range ⊔ princ.range
  have mem (v : D) : v ∈ R ↔ ∃ (b : D) (a : G), v = 2 • b + princ a := by
    rw [AddSubgroup.mem_sup]
    constructor
    · rintro ⟨_,⟨b,rfl⟩,_,⟨a,rfl⟩,h⟩
      exact ⟨b,a,h.symm⟩
    · rintro ⟨b,a,h⟩
      exact ⟨_,⟨b,rfl⟩,_,⟨a,rfl⟩,h.symm⟩
  let corr := e.symm.toAddMonoidHom.comp (AddMonoidHom.id (WeilDivisor X) -
    (zmultiplesHom _ (WeilDivisor.ofPoint o)).comp WeilDivisor.degree)
  have point (x : X) : corr (WeilDivisor.ofPoint x) ∈ R := by
    apply (mem _).mpr
    simpa [corr,WeilDivisor.pointDifference] using pairs x
  have all (d : WeilDivisor X) : corr d ∈ R := by
    apply WeilDivisor.induction_add_ofPoint (P := fun t ↦ corr t ∈ R) _ _ d
    · rw [map_zero]
      exact R.zero_mem
    · intro t x
      rw [map_add]
      exact R.add_mem_cancel_right (point x)
  apply (mem _).mp
  simpa [corr,hz] using all (e z)

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [CompactSpace C]
  (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f] (dim : topologicalKrullDim C = 1)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "D" => (etaleCartierSequence C).X₃
local notation "P" x:arg => Scheme.pointSmallEtale (curveClosedPoint f x)
omit [CompactSpace C] in
/-- A closed point on a positive-dimensional integral curve is distinct from
the generic point. -/
theorem closedPoint_ne_curveGeneric (x : closedPoints C) (dim : topologicalKrullDim C = 1) :
    x.val ≠ genericPoint C := by
  intro eq
  have one (y : C) : y = x.val :=
    ((show x.val ⤳ y by rw [eq]; exact genericPoint_specializes y).mem_closed x.property (Set.mem_singleton _))
  let : Subsingleton C := ⟨fun a b ↦ (one a).trans (one b).symm⟩
  have h := topologicalKrullDim_zero_of_discreteTopology C
  rw [dim] at h
  exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) h

/-- Normalized integer order on a closed stalk when the actual geometric
local ring there is a discrete valuation ring. -/
def curveCartierLocalOrder (x : closedPoints C)
    [IsDomain (etaleCartierRingGerm (curveClosedPoint f x))]
    [IsDiscreteValuationRing (etaleCartierRingGerm (curveClosedPoint f x))] :
    ((P x).sheafFiber (A := AddCommGrpCat.{0})).obj (D) ≃+ ℤ := by
  apply etaleCartierNonGenericStalkOrder
  rw [pointOfClosedPoint_apply]
  exact closedPoint_ne_curveGeneric x dim

/-- The group of étale Cartier germs at the geometric closed point x. -/
abbrev closedCartierStalk (x : closedPoints C) : AddCommGrpCat.{0} :=
  ((Scheme.pointSmallEtale (curveClosedPoint f x)).sheafFiber (A := AddCommGrpCat.{0})).obj
    (etaleCartierSequence C).X₃

variable (ord : ∀ x : closedPoints C, closedCartierStalk f x ≃+ ℤ)

open Classical in
/-- Integer orders on the actual geometric closed stalks give an identification
of the global Cartier divisors with TauCeti's finite Weil divisors. -/
def geometricCartierWeilDivisors : Sheaf.H.{0} (D) 0 ≃+ WeilDivisor (closedPoints C) :=
  (geometricCurveCartierCycles f dim).trans ((DFinsupp.mapRange.addEquiv (β₁ := fun x ↦ (closedCartierStalk f x : Type))
    (β₂ := fun _ : closedPoints C ↦ ℤ) ord).trans (finsuppAddEquivDFinsupp (ι := closedPoints C) (M := ℤ)).symm)

/-- Every integer occurs as the total order of an actual Cartier divisor.
A closed point exists by quasi-compactness, and its residue field is the base field. -/
theorem geometricCartierDegree_surjective :
    Function.Surjective (WeilDivisor.degree.comp (geometricCartierWeilDivisors f dim ord).toAddMonoidHom) := by
  obtain ⟨x,_,hx⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := C))
  let : Nonempty (closedPoints C) := ⟨⟨x,hx⟩⟩
  exact WeilDivisor.degree_surjective.comp (geometricCartierWeilDivisors f dim ord).surjective

variable {U : Scheme.{0}} (j : U ⟶ C) [IsOpenImmersion j] [Finite {x : C // x ∉ Set.range j}]
variable (e : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0 ≃+ WeilDivisor (closedPoints C))
  (o : closedPoints C)
  (principal : ∀ a, WeilDivisor.degree (e (principalEtaleCartierDivisor C a)) = 0)
  (pairs : ∀ x, ∃ (b : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0) (a : Additive C.functionFieldˣ),
    e.symm (WeilDivisor.pointDifference x o) = 2 • b + principalEtaleCartierDivisor C a)
  (two : IsUnit (2 : Γ(C,⊤)))

/-- The compact mod-two trace for a Weil divisor presentation, in particular
the presentation given by the normalized orders on the closed-point stalks. -/
def compactDegreeOfPointDifferences : compactCohomology j (constantModTwoModule U) 2 ≃+ ZMod 2 := by
  let degree := WeilDivisor.degree.comp e.toAddMonoidHom
  have point : degree (e.symm (WeilDivisor.ofPoint o)) = 1 := by
    change WeilDivisor.degree (e (e.symm _)) = 1
    rw [AddEquiv.apply_symm_apply,WeilDivisor.degree_ofPoint]
  exact geometricCompactCartierDegree f dim j degree principal point
    (weilDegreeZero_parity e (principalEtaleCartierDivisor C) o pairs) two

/-- The compact Kummer class of a given divisor is sent to the parity of
the sum of its Weil coefficients. -/
theorem compactDegreeOfPointDifferences_divisor (z : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0) :
    compactDegreeOfPointDifferences f dim j e o principal pairs two
      ((compactModTwoComparison k j f).symm (modTwoChernClass C two
        (Sheaf.H.δ (etaleCartierSequence_shortExact C) 0 1 rfl z))) = (WeilDivisor.degree (e z) : ZMod 2) := by
  unfold compactDegreeOfPointDifferences
  apply geometricCompactCartierDegree_divisor


end DimensionGrowth.EtaleCompactSections
