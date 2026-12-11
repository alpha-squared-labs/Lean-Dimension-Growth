/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzCohenMacaulayPencil
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.RegularSections
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionAssociatedPoints
public import StacksFrontier.AlgebraicGeometry.NonvanishingOpen.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.StructureSheafStalk
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.Topology.Noetherian.GenericPointsDenseOpen
import StacksFrontier.Topology.Dimension.Krull

/-! The sheaf injection in Katz, Lemma 9 (pp. 883–884), for sections
of an invertible module on a Noetherian Cohen–Macaulay scheme. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.Divisors
open scoped Stacks.ModuleStalk
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On a Cohen–Macaulay scheme every associated point is the generic
point of a component, including on nonreduced schemes. -/
theorem cmScheme_associated_generic {X : Scheme.{0}} [IsLocallyNoetherian X]
    (cm : AlgebraicGeometry.IsCohenMacaulay X) {x : X} (hx : x ∈ schemeAssociatedPoints X) :
    x ∈ genericPoints X := by
  let R := X.presheaf.stalk x
  obtain ⟨v,hv⟩ := isAssociatedPoint_iff_annihilator_span_eq.mp hx
  let e := structureSheafStalkLinearEquiv X x
  have assoc : IsAssociatedPrime (IsLocalRing.maximalIdeal R) R := by
    apply e.isAssociatedPrime_iff.mp
    apply isAssociatedPrime_iff.mpr
    refine ⟨inferInstance, v, ?_⟩
    rw [← hv]
    ext a
    simp [Submodule.mem_colon_singleton]
  have hz := Module.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes (S := R) (N := R) |>.mpr assoc
  have hd := cmScheme_stalk_depth cm x
  rw [show Module.depth R (IsLocalRing.maximalIdeal R) R = 0 from hz] at hd
  apply (mem_genericPoints_iff_isMax X x).mpr
  apply Order.coheight_eq_zero.mp
  exact WithBot.coe_injective (hd.trans (ringKrullDim_stalk_eq_coheight x)).symm

/-- For an intrinsic section of a line bundle on the geometric scheme
in Katz (H1′), density of its nonvanishing locus supplies the monomorphism
in the fibre's short exact sequence. -/
theorem cmScheme_section_regular {X : Scheme.{0}} [IsNoetherian X]
    (cm : AlgebraicGeometry.IsCohenMacaulay X) (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : L.sections) (dense : Dense (Stacks.Ample.nonvanishingLocus L (s.eval (op ⊤)))) :
    AlgebraicGeometry.IsRegularSection X.sheaf.obj X.ringCatSheaf.property s := by
  let : Stacks.Ample.IsInvertibleModule X L := ‹AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L›
  apply (isRegularSection_iff_forall_associatedPoint_notMem_maximalSmul L s).mpr
  intro x hx
  exact NoetherianSpace.mem_of_mem_genericPoints_of_dense
    (Stacks.NonvanishingOpen.isOpen_nonvanishingLocus X L (s.eval (op ⊤))) dense
    (cmScheme_associated_generic cm hx)

/-- A point on each component where D vanishes and H is nonzero makes
every H − tD regular, for arbitrary sections of the same line bundle.
In the Katz pencil such points lie on L = 0. -/
theorem pencil_section_regular_of_component_points {X : Scheme.{0}} [IsNoetherian X]
    (cm : AlgebraicGeometry.IsCohenMacaulay X) (M : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    (H D : Γ(M, ⊤))
    (witness : ∀ C ∈ irreducibleComponents X, ∃ x ∈ C,
      x ∈ Stacks.Ample.nonvanishingLocus M H ∧ x ∉ Stacks.Ample.nonvanishingLocus M D)
    (t : Γ(X, ⊤)) (s : M.sections) (hs : s.eval (op ⊤) = H - t • D) :
    AlgebraicGeometry.IsRegularSection X.sheaf.obj X.ringCatSheaf.property s := by
  let : Stacks.Ample.IsInvertibleModule X M :=
    ‹AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M›
  apply cmScheme_section_regular cm
  rw [hs]
  apply (show Dense (genericPoints X) from dense_iff_closure_eq.mpr genericPoints.closure).mono
  intro y hy
  obtain ⟨x,hx,hH,hD⟩ := witness (closure ({y} : Set X)) hy
  apply (specializes_iff_mem_closure.mpr hx).mem_open (Stacks.NonvanishingOpen.isOpen_nonvanishingLocus X M _)
  have hscaled : x ∉ Stacks.Ample.nonvanishingLocus M (t • D) :=
    fun h ↦ hD (Stacks.Ample.nonvanishingLocus_smul_subset M t D h)
  rw [Stacks.Ample.mem_nonvanishingLocus_iff] at hH hscaled ⊢
  push Not at hscaled
  rw [map_sub]
  intro hz
  exact hH (by simpa using (Stacks.ModuleStalk.maximalSmul M x).add_mem hz hscaled)

/-- In the intrinsic pencil one may test Katz's dimension comparison on
the underlying sets: Z(H) ∩ Z(L) has smaller dimension than C ∩ Z(L)
for every component C, and the coefficient D = LG vanishes on Z(L). -/
theorem pencil_section_regular_of_section_dimension {X : Scheme.{0}} [IsNoetherian X]
    (cm : AlgebraicGeometry.IsCohenMacaulay X) (M : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    (H D : Γ(M, ⊤)) (Z : Set X) (hD : Disjoint Z (Stacks.Ample.nonvanishingLocus M D))
    (dim : ∀ C ∈ irreducibleComponents X,
      topologicalKrullDim (Z ∩ (Stacks.Ample.nonvanishingLocus M H)ᶜ : Set X) <
        topologicalKrullDim (C ∩ Z : Set X))
    (t : Γ(X, ⊤)) (s : M.sections) (hs : s.eval (op ⊤) = H - t • D) :
    AlgebraicGeometry.IsRegularSection X.sheaf.obj X.ringCatSheaf.property s := by
  apply pencil_section_regular_of_component_points cm M H D _ t s hs
  intro C hC
  have h : ¬ (C ∩ Z : Set X) ⊆ Z ∩ (Stacks.Ample.nonvanishingLocus M H)ᶜ :=
    fun sub ↦ (dim C hC).not_ge (topologicalKrullDim_le_of_subset sub)
  obtain ⟨x,hx,hout⟩ := Set.not_subset.mp h
  exact ⟨x,hx.1,not_not.mp (fun hH ↦ hout ⟨hx.2,hH⟩),Set.disjoint_left.mp hD hx.2⟩

end DimensionGrowth.Katz
