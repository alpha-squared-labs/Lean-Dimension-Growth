/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonComplementCohomology
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveGeometricPoints
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleTwoPowerConstantVanishing
import Mathlib.Algebra.Category.Grp.Ulift
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.AffineAnalogProper.RestrictionThroughUnit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ClosedComplement

/-! Étale restriction from projective space to its homogeneous closed
subscheme. Localization and the ordinary complement bound leave only
nondegeneracy of the compactly supported duality pairing. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MvPolynomial
open Stacks.EtaleCohomology
namespace DimensionGrowth.Marmon

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- The union of the principal opens is exactly the complement of
the closed image, for every homogeneous system over a field. -/
theorem projectiveComplement_range {K : Type} [Field K] {n r : ℕ}
    (fs : Fin r → Poly K n) (ds : Fin r → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (ds i)) :
    Set.range (projectiveComplement fs).ι.base = (Set.range (fibreInclusion fs ds hom).base)ᶜ := by
  classical
  rw [Scheme.Opens.range_ι]
  ext p
  rw [Set.mem_compl_iff, mem_fibreInclusion_range]
  change p ∈ (⨆ i, Proj.basicOpen _ (fs i)) ↔ ¬ Ideal.span (Set.range fs) ≤ p.asHomogeneousIdeal.toIdeal
  simp only [TopologicalSpace.Opens.mem_iSup, Proj.mem_basicOpen, Ideal.span_le, Set.range_subset_iff, not_forall]
  rfl

theorem closedRestriction_of_compactVanishing {X Z U : Scheme.{0}}
    (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X) [IsOpenImmersion j]
    (ranges : Set.range j.base = (Set.range i.base)ᶜ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) (q : ℕ)
    (left : Subsingleton (Sheaf.H.{1} (openClosedShortComplex.{0,0} i j ranges F).X₁ q)) :
    Function.Injective (etaleCohomologyRestrictionMap.{0,0,1} i F q) ∧
    (Subsingleton (Sheaf.H.{1} (openClosedShortComplex.{0,0} i j ranges F).X₁ (q+1)) →
     Function.Surjective (etaleCohomologyRestrictionMap.{0,0,1} i F q)) := by
  let S := openClosedShortComplex.{0,0} i j ranges F
  have exactSeq := openClosedShortComplex_shortExact.{0,0} i j ranges F
  let adj := etaleAbelianInverseImageDirectImageAdj.{0,0} i
  let Z₁ := AddCommGrpCat.of (ULift.{1} ℤ)
  let A := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj Z₁
  let G := (etaleAbelianInverseImage.{0,0} i).obj F
  let e := (etaleAbelianInverseImageConstantIso.{0,0} i).app Z₁
  have eqn (x : Sheaf.H.{1} F q) :
      etaleCohomologyRestrictionMap.{0,0,1} i F q x =
        (Ext.mk₀ e.inv).comp (Stacks.ExtAdjunction.extMap adj A G q (Sheaf.H.map S.g q x)) (zero_add q) := by
    rw [etaleCohomologyRestrictionMap_apply, Stacks.ExtAdjunction.mapExactFunctor_eq_extMap_comp_unit adj]
    rfl
  have middle := Stacks.ExtAdjunction.extMap_bijective adj A G q
  have constant := Stacks.ExtAdjunction.precomp_mk₀_bijective_of_isIso e.inv (Z := G) q
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have unit := (etaleCohomologyRestrictionMap_eq_zero_iff_comp_unit_eq_zero i F q x).mp hx
    obtain ⟨v,hv⟩ := Sheaf.H.longSequence_exact₂ exactSeq x unit
    rw [← hv, left.elim v 0, map_zero]
  · intro next y
    obtain ⟨b,hb⟩ := constant.surjective y
    obtain ⟨a,ha⟩ := middle.surjective b
    obtain ⟨x,hx⟩ := Sheaf.H.longSequence_exact₃ exactSeq a rfl (next.elim _ 0)
    exact ⟨x,by rw [eqn, hx, ha]; exact hb⟩

/-- For the actual restriction to the homogeneous closed subscheme of
`r+1` positive-degree equations in projective `N`-space, duality on its
open complement gives injectivity at degree `N-r-1` and an isomorphism
below. The dual sheaf may be killed by any fixed power of two. -/
theorem projectiveFibre_restriction_of_duality {K : Type} [Field K] [IsSepClosed K] [NeZero (2 : K)]
    {N r : ℕ} (fs : Fin (r+1) → Poly K (N+1)) (ds : Fin (r+1) → ℕ)
    (hom : ∀ i, (fs i).IsHomogeneous (ds i+1)) (room : r < N)
    (F : Sheaf (AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (N+1)) K)).smallEtaleTopology AddCommGrpCat.{1})
    (D : Sheaf (projectiveComplement fs).toScheme.smallEtaleTopology AddCommGrpCat.{1})
    (a : ℕ) (ann : 2^a • 𝟙 D = 0) {B : Type*} [AddCommGroup B]
    (pair : ∀ t ≤ N-(r+1), Sheaf.H.{1} ((extensionByZero.{0,0} (projectiveComplement fs).ι).obj
      ((etaleRestriction.{0,0} (projectiveComplement fs).ι).obj F)) t →+
        (Sheaf.H.{1} D (2*N-t) →+ B))
    (nondegenerate : ∀ t ht, Function.Injective (pair t ht)) (q : ℕ) (low : q ≤ N-(r+1)) :
    Function.Injective (etaleCohomologyRestrictionMap.{0,0,1} (fibreInclusion fs (fun i ↦ ds i+1) hom) F q) ∧
    (q < N-(r+1) → Function.Bijective
      (etaleCohomologyRestrictionMap.{0,0,1} (fibreInclusion fs (fun i ↦ ds i+1) hom) F q)) := by
  let U := projectiveComplement fs
  let i := fibreInclusion fs (fun i ↦ ds i+1) hom
  have ranges := projectiveComplement_range fs _ hom
  let S := openClosedShortComplex.{0,0} i U.ι ranges F
  have compact (t : ℕ) (ht : t ≤ N-(r+1)) : Subsingleton (Sheaf.H.{1} S.X₁ t) := by
    have : Subsingleton (Sheaf.H.{1} D (2*N-t)) :=
      projectiveComplement_binaryVanishing fs ds hom a D ann _ (by omega)
    exact (nondegenerate t ht).subsingleton
  obtain ⟨inj,surj⟩ := closedRestriction_of_compactVanishing i U.ι ranges F q (compact q low)
  exact ⟨inj,fun h ↦ ⟨inj,surj (compact (q+1) (by omega))⟩⟩

/-- The constant cyclic étale coefficient sheaf in the universe of the
projective localization sequence. -/
abbrev projectiveConstantCoefficient (X : Scheme.{0}) (m : ℕ) :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj
    (AddCommGrpCat.uliftFunctor.{1,0}.obj (AddCommGrpCat.of (ZMod m)))

/-- Vanishing of compactly supported cohomology in one degree on an open
complement lifts from modulo two to every positive binary precision. -/
theorem complementCompactVanishing_of_binary {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (t : ℕ) (binary : Subsingleton (Sheaf.H.{1} ((extensionByZero.{0,0} j).obj
      ((etaleRestriction.{0,0} j).obj (projectiveConstantCoefficient X 2))) t)) (a : ℕ) :
    Subsingleton (Sheaf.H.{1} ((extensionByZero.{0,0} j).obj
      ((etaleRestriction.{0,0} j).obj (projectiveConstantCoefficient X (2^(a+1))))) t) := by
  have := extensionByZero_exact.{0,0} j
  let C := AddCommGrpCat.uliftFunctor.{1,0} ⋙ constantSheaf X.smallEtaleTopology AddCommGrpCat.{1} ⋙
    etaleRestriction.{0,0} j ⋙ extensionByZero.{0,0} j
  induction a with
  | zero => simpa only [Nat.zero_add, pow_one] using binary
  | succ a ih =>
    obtain ⟨f,w,seq⟩ := primePowerReduction_shortExact 2 (a+1)
    have exactSeq := seq.map_of_exact C
    apply subsingleton_of_forall_eq 0
    intro y
    obtain ⟨x, hx⟩ := Sheaf.H.longSequence_exact₂ exactSeq y (ih.elim _ 0)
    exact hx.symm.trans ((congrArg (Sheaf.H.map (C.map f) t) (binary.elim x 0)).trans (map_zero _))

/-- Weak Lefschetz for every binary precision follows from a single
nondegenerate compact pairing modulo two on the original open complement. -/
theorem projectiveFibre_restriction_of_binaryDuality {K : Type} [Field K] [IsSepClosed K] [NeZero (2 : K)]
    {N r : ℕ} (fs : Fin (r+1) → Poly K (N+1)) (ds : Fin (r+1) → ℕ)
    (hom : ∀ i, (fs i).IsHomogeneous (ds i+1)) (room : r < N)
    (D : Sheaf (projectiveComplement fs).toScheme.smallEtaleTopology AddCommGrpCat.{1})
    (ann : 2 • 𝟙 D = 0) {B : Type*} [AddCommGroup B]
    (pair : ∀ t ≤ N-(r+1), Sheaf.H.{1} ((extensionByZero.{0,0} (projectiveComplement fs).ι).obj
      ((etaleRestriction.{0,0} (projectiveComplement fs).ι).obj
        (projectiveConstantCoefficient _ 2))) t →+ (Sheaf.H.{1} D (2*N-t) →+ B))
    (nondegenerate : ∀ t ht, Function.Injective (pair t ht))
    (a q : ℕ) (low : q ≤ N-(r+1)) :
    let f := etaleCohomologyRestrictionMap.{0,0,1} (fibreInclusion fs (fun i ↦ ds i+1) hom)
      (projectiveConstantCoefficient _ (2^(a+1))) q
    Function.Injective f ∧ (q < N-(r+1) → Function.Bijective f) := by
  let U := projectiveComplement fs
  let i := fibreInclusion fs (fun i ↦ ds i+1) hom
  have ranges := projectiveComplement_range fs _ hom
  let F := projectiveConstantCoefficient (AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (N+1)) K)) (2^(a+1))
  have compact (t : ℕ) (ht : t ≤ N-(r+1)) :
      Subsingleton (Sheaf.H.{1} (openClosedShortComplex.{0,0} i U.ι ranges F).X₁ t) := by
    apply complementCompactVanishing_of_binary U.ι t _ a
    have : Subsingleton (Sheaf.H.{1} D (2*N-t)) :=
      projectiveComplement_binaryVanishing fs ds hom 1 D (by simpa only [pow_one] using ann) _ (by omega)
    exact (nondegenerate t ht).subsingleton
  obtain ⟨inj, surj⟩ := closedRestriction_of_compactVanishing i U.ι ranges F q (compact q low)
  exact ⟨inj, fun h ↦ ⟨inj, surj (compact (q+1) (by omega))⟩⟩

end DimensionGrowth.Marmon
