/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierFiniteSupportHeart
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorFrequency
import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierLineConstructibleHeart
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowSerreImage
import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact

/-! The triangulated structure and the geometric upper support inequalities
on the bounded constructible category of the finite Fourier transform. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated CategoryTheory.Pretriangulated
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "A" => EtaleModules.{0,0} Λ (V)
local notation "P" => vectorBoundedConstructible k m Λ
local notation "C" => (P).FullSubcategory
local notation "U" n:arg => vectorUpperCondition k m Λ n

/-- The category in which the normalized integral was defined is a
triangulated full subcategory of the bounded-below étale derived category. -/
instance vectorBoundedConstructible_triangulated : (P).IsTriangulated := by
  let S := IsConstructibleEtaleModule (X := (V)) Λ
  have : S.IsSerreClass := constructibleSerre Λ (V)
  have : (DerivedCategoryB.derivedCategoryBBounded S).IsClosedUnderIsomorphisms :=
    DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms S (WeakSerre.isWeakSerre_of_isWeakSerreClass S)
  exact inferInstanceAs ((DerivedCategoryB.derivedCategoryBBounded S).inverseImage DerivedCategory.Plus.ι).IsTriangulated

/-- Shifting by `a` subtracts `a` from the admissible signed support bound. -/
theorem vectorUpperCondition_shift (K : (C)) (t a : ℤ) : (U t) (K⟦a⟧) ↔ (U (a+t)) K := by
  let H := DerivedCategory.Plus.homologyFunctor (A) 0
  let e (i : ℤ) : (DerivedCategory.Plus.homologyFunctor (A) i).obj (K⟦a⟧).obj ≅
      (DerivedCategory.Plus.homologyFunctor (A) (a+i)).obj K.obj :=
    (DerivedCategory.Plus.homologyFunctor (A) i).mapIso (((P).ι.commShiftIso a).app K) ≪≫
    (H.shiftIso a i (a+i) rfl).app K.obj
  constructor
  · intro h i s n hn hi
    let S := etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb s.hom
    have h' := h (i-a) s n hn (by omega)
    have ei : a+(i-a) = i := by omega
    exact h'.of_iso (S.mapIso (e (i-a) ≪≫ eqToIso (by rw [ei]))).symm
  · intro h i s n hn hi
    exact (h (a+i) s n hn (by omega)).of_iso
      ((etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb s.hom).mapIso (e i))

omit [Finite Λ] in
/-- Increasing the upper support bound preserves it. -/
theorem vectorUpperCondition_mono {t t' : ℤ} (h : t ≤ t') : (U t) ≤ (U t') :=
  fun _ hu i s n hn hi ↦ hu i s n hn (lt_of_le_of_lt h hi)

/-- A single distinguished triangle separating the upper support condition
from its right orthogonal, for each object. -/
@[expose] def HasVectorPerverseTruncations : Prop :=
  ∀ K : (C), ∃ (X Y : (C)) (_ : (U 0) X) (_ : (U 0).rightOrthogonal Y)
    (f : X ⟶ K) (g : K ⟶ Y) (h : Y ⟶ X⟦(1 : ℤ)⟧),
    Triangle.mk f g h ∈ distTriang (C)

/-- The existence of geometric truncations in degree zero suffices in all
degrees, with the lower half uniquely prescribed by orthogonality. -/
@[expose] def vectorPerverseTStructure (trunc : HasVectorPerverseTruncations k m Λ) :
    TStructure (C) where
  le n := U n
  ge n := (U (n-1)).rightOrthogonal
  le_shift n a n' eq X hX :=
    (vectorUpperCondition_shift k m Λ X n' a).mpr (eq.symm ▸ hX)
  ge_shift n a n' eq K hK X f hX := by
    let adj := (shiftEquiv (C) a).symm.toAdjunction
    apply (adj.homEquiv X K).symm.injective
    rw [adj.homEquiv_counit (g := (0 : X ⟶ K⟦a⟧))]
    change _ = (shiftFunctor (C) (-a)).map 0 ≫ _
    rw [Functor.map_zero, zero_comp]
    apply hK
    apply (vectorUpperCondition_shift k m Λ X (n-1) (-a)).mpr
    rwa [show -a + (n-1) = n'-1 by omega]
  zero' {_ _} f hX hY := hY f hX
  le_zero_le := vectorUpperCondition_mono k m Λ (by decide)
  ge_one_le := ObjectProperty.antitone_rightOrthogonal
    (vectorUpperCondition_mono k m Λ (by omega))
  exists_triangle_zero_one := trunc

/-- Conversely, any t-structure with the geometric upper inequalities
provides precisely the required support and orthogonality triangles. -/
theorem hasVectorPerverseTruncations_of_tStructure (T : TStructure (C))
    (le_eq : ∀ n, T.le n = U n) : HasVectorPerverseTruncations k m Λ := by
  intro K
  obtain ⟨X,Y,hX,hY,f,g,h,dist⟩ := T.exists_triangle_zero_one K
  refine ⟨X,Y,le_eq 0 ▸ hX,?_,f,g,h,dist⟩
  intro Z a hZ
  exact T.zero' a ((le_eq 0).symm ▸ hZ) hY

variable [Fintype k] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
local notation "F" => boundedConstructibleVectorTransform k m Λ ψ B o j
variable (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
  (sum : ∑ x : k, ψ x = 0) (unit : IsUnit (Fintype.card k : Λ))

include jl sum unit in
/-- The normalized Fourier equivalence preserves and reflects both halves of the
middle-perverse t-structure determined by the truncation triangles. -/
theorem boundedConstructibleVectorTransform_perverseBounds
    (trunc : HasVectorPerverseTruncations k m Λ) (X : (C)) (n : ℤ) :
    let t := vectorPerverseTStructure k m Λ trunc
    (t.IsLE ((F).obj X) n ↔ t.IsLE X n) ∧ (t.IsGE ((F).obj X) n ↔ t.IsGE X n) := by
  let t := vectorPerverseTStructure k m Λ trunc
  constructor
  · exact (t.le_iff_isLE _ _).symm.trans ((vectorUpperCondition_transform_iff k m Λ ψ B o j jl sum unit X n).trans (t.le_iff_isLE _ _))
  · exact (t.ge_iff_isGE _ _).symm.trans ((vectorLowerOrthogonal_transform_iff k m Λ ψ B o j jl sum unit X n).trans (t.ge_iff_isGE _ _))

end DimensionGrowth.Fourier
