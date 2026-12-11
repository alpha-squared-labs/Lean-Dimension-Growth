/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzIntrinsicPencilSingular
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleVanishingFiniteSupport
import StacksFrontier.Topology.Dimension.DimensionLEOne
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! Katz, Theorem 13, p. 885, and SGA 7 I, Exposé I, 4.3.
The singular-locus input for specialization on the special fibre. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleNearbyCycles
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard HasExt.standard
variable {R : Type} [CommRing R] {Z X U : Scheme.{0}}
variable {k : Type} [Field k] (f : Z ⟶ Spec (.of k)) [LocallyOfFiniteType f]

include f in
/-- If a sheaf has zero geometric stalks at the regular points, the dimension of
the closed singular locus bounds the dimension of the support in the sense of SGA 4 XIV. -/
theorem supportDimLE_of_singularLocus (G : Sheaf Z.smallEtaleTopology (ModuleCat.{0} R))
    (d : ℕ) (dim : topologicalKrullDim (singularLocus Z) ≤ d)
    (regular : ∀ x ∈ regularLocus Z, IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj G)) :
    supportDimLE G d :=
  supportDimLE_of_closed G (singularLocus Z) (isClosed_singularLocus_over_field f) d dim
    (fun x hx => regular x (not_not.mp hx))

variable (j : U ⟶ X) (i : Z ⟶ X) (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))

include f in
/-- For isolated singularities on a finite type special fibre over an algebraically
closed field, the points of the singular locus give the finite geometric support in SGA 7 I, 4.3. -/
theorem globalSpecialization_of_isolated_singularLocus [IsAlgClosed k] [QuasiCompact f] [IsSeparated f]
    (n : ℕ) (dim : topologicalKrullDim (singularLocus Z) ≤ 0)
    (upper : ∀ q : ℕ, n < q → IsZero ((nearby j i F).homology (q : ℤ)))
    (regular : ∀ q : ℤ, -1 ≤ q → ∀ x ∈ regularLocus Z,
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj ((vanishing j i F).homology q))) :
    Function.Surjective (globalSpecialization j i F ((n : ℤ) + 1)) ∧
      ∀ m : ℤ, (n : ℤ) + 1 < m → Function.Bijective (globalSpecialization j i F m) := by
  classical
  let S := singularLocus Z
  have closed : IsClosed S := isClosed_singularLocus_over_field f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian Z := {}
  have : QuasiSober S := closed.isClosedEmbedding_subtypeVal.quasiSober
  have : Finite S := Finite.of_finite_univ (Stacks.Topology.Dimension.finite_of_topologicalKrullDim_le_zero dim)
  have pointClosed (x : S) : IsClosed ({x.val} : Set Z) := by
    simpa only [Set.image_singleton] using closed.isClosedEmbedding_subtypeVal.isClosedMap _
      (Stacks.Topology.Dimension.isClosed_singleton_of_topologicalKrullDim_le_zero dim x)
  let points (x : S) := pointOfClosedPoint f x.val (pointClosed x)
  let (x : S) : IsClosedImmersion (points x) := isClosedImmersion_of_comp_eq_id f _ (pointOfClosedPoint_comp ..)
  apply globalSpecialization_isolated points j i F n upper
  · intro x y h
    exact Subtype.ext (by simpa [points] using h)
  · intro q hq x outside
    apply regular q hq x
    by_contra singular
    exact outside ⟨x, singular⟩ (pointOfClosedPoint_apply ..).symm

section Pencil
open Stacks.Ample Stacks.TensorPowers Stacks.GradedSections Stacks.SectionProduct
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
variable {W : Scheme.{0}} (g : W ⟶ Spec (.of k)) [IsProper g]
  (A : W.Modules) [IsInvertibleModule W A] (m : ℕ) (L : powSections A 1) (G : powSections A m)
  (H : Γ(natTensorPow A (1+m), ⊤)) (amp : IsAmple W A)

/-- Geometric parameter fibre of the total incidence scheme. -/
abbrev geometricPencilFibre (z : AlgebraicClosure k) : Scheme.{0} :=
  pullback (intrinsicTotalProjection g A m L G H) (pencilFieldParameter (k := k) z)

/-- The fixed double section on the ambient scheme after a change of scalars. -/
abbrev pencilFixedSectionAfter {Y : Scheme.{0}} (a : Y ⟶ W) : Scheme.{0} :=
  let J := (intrinsicSectionIdeal (natTensorPow A 1) (globalSection W _ L)).comap a
  let I := (intrinsicSectionIdeal (natTensorPow A (1 + m)) H).comap a
  (I.comap J.subschemeι).subscheme

variable (geom : IsIntegral (pullback g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))) ∨
    (∀ C ∈ irreducibleComponents W, topologicalKrullDim C = topologicalKrullDim W))
  (base : topologicalKrullDim ((intrinsicSectionIdeal (natTensorPow A (1+m)) H).comap
    (intrinsicSectionIdeal (natTensorPow A 1) (globalSection W _ L)).subschemeι).subscheme + 2 ≤ topologicalKrullDim W)
  (z : AlgebraicClosure k)
variable (j : U ⟶ X) (i : geometricPencilFibre g A m L G H z ⟶ X)
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))

include amp geom base in
/-- Lemma 12 bounds the support of a sheaf whose geometric stalks vanish at the regular
points of this member, in particular each applicable vanishing-cycle sheaf. -/
theorem geometricPencilFibre_supportDimLE
    (B : Sheaf (geometricPencilFibre g A m L G H z).smallEtaleTopology (ModuleCat.{0} R)) (d : ℕ)
    (bound : max 0 (topologicalKrullDim (singularLocus (pencilFixedSectionAfter A m L H
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))))) + 1) ≤ d)
    (regular : ∀ x ∈ regularLocus (geometricPencilFibre g A m L G H z),
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj B)) : supportDimLE B d := by
  let π := intrinsicTotalProjection g A m L G H
  let t := pencilFieldParameter (k := k) z
  have : IsProper π := intrinsicTotalProjection_proper g A m L G H
  exact supportDimLE_of_singularLocus (pullback.snd π t) B d
    ((geometricPencilFibre_singularLocus_dimension g A m L G H amp geom base z).trans bound) regular

include amp geom base in
/-- The specialization range of Katz, Theorem 13, for every dimension of the singular
locus. The remaining étale inputs are the positive-degree support estimate of SGA 7 I, 4.2,
local acyclicity on the regular locus, and the support cohomological dimension bound. -/
theorem geometricPencilFibre_specialization_of_support
    (n d : ℕ) (hd : d ≤ n)
    (bound : max 0 (topologicalKrullDim (singularLocus (pencilFixedSectionAfter A m L H
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))))) + 1) ≤ d)
    (nearbyBound : ∀ q : ℕ, 0 < q → supportDimLE ((nearby j i F).homology q) ((n : ℤ)-q))
    (regular : ∀ q : ℤ, -1 ≤ q → ∀ x ∈ regularLocus (geometricPencilFibre g A m L G H z),
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj ((vanishing j i F).homology q)))
    (cd : ∀ (q : ℤ) (r p : ℕ), supportDimLE ((vanishing j i F).homology q) r → 2*r < p →
      Subsingleton (Abelian.Ext.{1} ((constantSheaf (geometricPencilFibre g A m L G H z).smallEtaleTopology
        (ModuleCat.{0} R)).obj (ModuleCat.of R R)) ((vanishing j i F).homology q) p)) :
    Function.Surjective (globalSpecialization j i F ((n : ℤ)+d+1)) ∧
      ∀ b : ℤ, (n : ℤ)+d+1 < b → Function.Bijective (globalSpecialization j i F b) := by
  have singular (q : ℤ) (hq : -1 ≤ q) : supportDimLE ((vanishing j i F).homology q) d :=
    geometricPencilFibre_supportDimLE g A m L G H amp geom base z _ d bound (regular q hq)
  apply globalSpecialization_range_of_support j i F n d (by omega) _ singular cd
  intro q hq
  by_cases pos : 0 < q
  · lift q to ℕ using pos.le
    exact positive_support_of_nearby j i F q (by omega) _ (nearbyBound q (by omega))
  · intro x hx
    obtain ⟨r, dim, low⟩ := singular q hq x hx
    exact ⟨r,dim,by omega⟩

include amp geom base in
/-- If the fixed section is geometrically regular, Lemma 12 gives isolated singularities
on every geometric member. SGA 7 I, 4.3 gives specialization from nearby-cycle vanishing
above n and local acyclicity at regular points. -/
theorem geometricPencilFibre_specialization_of_regular_fixedSection
    (fixed : singularLocus (pencilFixedSectionAfter A m L H
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))))) = ∅) (n : ℕ)
    (upper : ∀ q : ℕ, n < q → IsZero ((nearby j i F).homology (q : ℤ)))
    (regular : ∀ q : ℤ, -1 ≤ q → ∀ x ∈ regularLocus (geometricPencilFibre g A m L G H z),
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj ((vanishing j i F).homology q))) :
    Function.Surjective (globalSpecialization j i F ((n : ℤ) + 1)) ∧
      ∀ b : ℤ, (n : ℤ) + 1 < b → Function.Bijective (globalSpecialization j i F b) := by
  let π := intrinsicTotalProjection g A m L G H
  let t := pencilFieldParameter (k := k) z
  have : IsProper π := intrinsicTotalProjection_proper g A m L G H
  have dim := geometricPencilFibre_singularLocus_dimension g A m L G H amp geom base z
  let Z := pencilFixedSectionAfter A m L H
    (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))))
  have emptyDim : topologicalKrullDim (∅ : Set Z) = ⊥ := (topologicalKrullDim_eq_bot_iff_isEmpty _).mpr inferInstance
  rw [fixed, emptyDim] at dim
  exact globalSpecialization_of_isolated_singularLocus (pullback.snd π t) j i F n (by simpa using dim) upper regular
end Pencil

end DimensionGrowth.Katz
