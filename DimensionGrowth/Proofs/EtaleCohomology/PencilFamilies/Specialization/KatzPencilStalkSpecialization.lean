/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzSingularSpecialization
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyStrictFibre

/-! The regular-locus input in Katz, Theorem 13, in terms of the stalks of RΨ. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleNearbyCycles
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard HasExt.standard
variable {R : Type} [CommRing R] {X U : Scheme.{0}} {k : Type} [Field k]

section Pencil
open Stacks.Ample Stacks.TensorPowers Stacks.GradedSections Stacks.SectionProduct
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
variable {W : Scheme.{0}} (g : W ⟶ Spec (.of k)) [IsProper g]
  (A : W.Modules) [IsInvertibleModule W A] (m : ℕ) (L : powSections A 1) (G : powSections A m)
  (H : Γ(natTensorPow A (1+m), ⊤)) (amp : IsAmple W A)

variable (geom : IsIntegral (pullback g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))) ∨
    (∀ C ∈ irreducibleComponents W, topologicalKrullDim C = topologicalKrullDim W))
  (base : topologicalKrullDim ((intrinsicSectionIdeal (natTensorPow A (1+m)) H).comap
    (intrinsicSectionIdeal (natTensorPow A 1) (globalSection W _ L)).subschemeι).subscheme + 2 ≤ topologicalKrullDim W)
  (z : AlgebraicClosure k)
variable (j : U ⟶ X) (i : geometricPencilFibre g A m L G H z ⟶ X)
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))

include amp geom base in
/-- In SGA 7 I, 4.2(ii), the singular-locus bound treats the low positive
degrees of the pencil, and 4.2(i) treats the degrees above n. Only the
positive degrees with n - d < q ≤ n need a sharper support estimate. -/
theorem geometricPencilFibre_nearbySupport_of_criticalDegrees (n d : ℕ)
    (bound : max 0 (topologicalKrullDim (singularLocus (pencilFixedSectionAfter A m L H
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))))) + 1) ≤ d)
    (regular : ∀ q : ℕ, 0 < q → ∀ x ∈ regularLocus (geometricPencilFibre g A m L G H z),
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj ((vanishing j i F).homology q)))
    (upper : ∀ q : ℕ, n < q → IsZero ((nearby j i F).homology (q : ℤ)))
    (critical : ∀ q : ℕ, 0 < q → n < q+d → q ≤ n →
      supportDimLE ((nearby j i F).homology q) ((n : ℤ)-q)) :
    ∀ q : ℕ, 0 < q → supportDimLE ((nearby j i F).homology q) ((n : ℤ)-q) := by
  intro q hq
  by_cases high : n < q
  · intro x hx
    exact (hx ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.map_isZero (upper q high))).elim
  by_cases close : n < q+d
  · exact critical q hq close (by omega)
  let e := nearbyCohomology j i F q ≪≫ (positiveCohomology j i F q hq).symm
  have low := geometricPencilFibre_supportDimLE g A m L G H amp geom base z
    ((nearby j i F).homology (q : ℤ)) d bound (fun x hx ↦
      (regular q hq x hx).of_iso ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.mapIso e))
  intro x hx
  obtain ⟨r, dim, hr⟩ := low x hx
  exact ⟨r, dim, by omega⟩

include amp geom base in
/-- For a member of the original pencil, regular-point local acyclicity only needs
degree zero and degrees 1 through n of nearby cycles. Higher degrees follow from the
SGA 7 I, 4.2(ii) support bound, even away from the regular locus. -/
theorem geometricPencilFibre_specialization_of_nearbyStalks
    (n d : ℕ) (hd : d ≤ n)
    (bound : max 0 (topologicalKrullDim (singularLocus (pencilFixedSectionAfter A m L H
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))))) + 1) ≤ d)
    (nearbyBound : ∀ q : ℕ, 0 < q → supportDimLE ((nearby j i F).homology q) ((n : ℤ)-q))
    (unit : ∀ x ∈ regularLocus (geometricPencilFibre g A m L G H z),
      IsIso (HomologicalComplex.homologyMap
        ((((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber (A := ModuleCat.{0} R)).mapHomologicalComplex
          (.up ℤ)).map (specialization j i F)) 0))
    (positive : ∀ t : ℕ, 0 < t → t ≤ n → ∀ x ∈ regularLocus (geometricPencilFibre g A m L G H z),
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj ((nearby j i F).homology (t : ℤ))))
    (cd : ∀ (q : ℤ) (r p : ℕ), supportDimLE ((vanishing j i F).homology q) r → 2*r < p →
      Subsingleton (Abelian.Ext.{1} ((constantSheaf (geometricPencilFibre g A m L G H z).smallEtaleTopology
        (ModuleCat.{0} R)).obj (ModuleCat.of R R)) ((vanishing j i F).homology q) p)) :
    Function.Surjective (globalSpecialization j i F ((n : ℤ)+d+1)) ∧
      ∀ b : ℤ, (n : ℤ)+d+1 < b → Function.Bijective (globalSpecialization j i F b) := by
  apply geometricPencilFibre_specialization_of_support g A m L G H amp geom base z j i F n d hd bound nearbyBound _ cd
  intro q _ x hx
  apply vanishingStalk_zero_of_degreeZero_and_positive j i F (geometricPoint x) (unit x hx) _ q
  intro t ht
  by_cases h : t ≤ n
  · exact positive t ht h x hx
  · exact ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber (A := ModuleCat.{0} R)).map_isZero
      (zero_of_supportDimLE_neg (nearbyBound t ht) (by omega))

include amp geom base in
/-- The regular-locus checks for Katz's pencil on the ordinary strict-local
generic fibres. Positive cohomology is only required through degree n. -/
theorem geometricPencilFibre_specialization_of_strictFibres [QuasiCompact j] [QuasiSeparated j]
    (n d : ℕ) (hd : d ≤ n)
    (bound : max 0 (topologicalKrullDim (singularLocus (pencilFixedSectionAfter A m L H
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))))) + 1) ≤ d)
    (nearbyBound : ∀ q : ℕ, 0 < q → supportDimLE ((nearby j i F).homology q) ((n : ℤ)-q))
    (unit : ∀ x ∈ regularLocus (geometricPencilFibre g A m L G H z),
      IsIso (strictFibreRestriction j i F (geometricPoint x)))
    (positive : ∀ q : ℕ, 0 < q → q ≤ n → ∀ x ∈ regularLocus (geometricPencilFibre g A m L G H z),
      IsZero (strictFibreCohomology j i F (geometricPoint x) q))
    (cd : ∀ (q : ℤ) (r p : ℕ), supportDimLE ((vanishing j i F).homology q) r → 2*r < p →
      Subsingleton (Abelian.Ext.{1} ((constantSheaf (geometricPencilFibre g A m L G H z).smallEtaleTopology
        (ModuleCat.{0} R)).obj (ModuleCat.of R R)) ((vanishing j i F).homology q) p)) :
    Function.Surjective (globalSpecialization j i F ((n : ℤ)+d+1)) ∧
      ∀ b : ℤ, (n : ℤ)+d+1 < b → Function.Bijective (globalSpecialization j i F b) :=
  geometricPencilFibre_specialization_of_nearbyStalks g A m L G H amp geom base z j i F n d hd bound nearbyBound
    (fun x hx ↦ ((MorphismProperty.isomorphisms (ModuleCat.{0} R)).arrow_mk_iso_iff
      (specializationZeroStrictFibreArrow j i F (geometricPoint x))).mpr (unit x hx))
    (fun q hq hn x hx ↦ (positive q hq hn x hx).of_iso (nearbyStalk_strictFibre j i F (geometricPoint x) q)) cd
end Pencil
end DimensionGrowth.Katz
