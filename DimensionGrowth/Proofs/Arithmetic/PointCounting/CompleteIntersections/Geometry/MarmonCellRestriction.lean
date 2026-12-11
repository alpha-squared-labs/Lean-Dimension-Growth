/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonAffineCell
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonGeometricRestriction
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtComparison

/-! Restriction across a single affine cell in projective space. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.Marmon
attribute [local instance] HasDerivedCategory.standard complementBinaryHasSheafify complementBinaryHasExt
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Localization across an affine cell yields injectivity one degree beyond
the isomorphism range. -/
theorem affineCell_boundaryComparison (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    (n : ℕ) (C : TauCeti.Compactification (Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* Poly K n))))
    {Z : Scheme.{0}} (g : Z ⟶ C.Xbar) [IsClosedImmersion g]
    (ranges : Set.range C.j.base = (Set.range g.base)ᶜ)
    (i a : ℕ) (low : i < 2*n) :
    let f := constantExtRestriction (ZMod (2^(a+1))) g i
    Function.Injective f ∧ (i+1 < 2*n → Function.Surjective f) := by
  let m := 2^(a+1)
  let F := projectiveConstantCoefficient C.Xbar m
  have van (t : ℕ) (ht : t ≠ 2*n) : Subsingleton (Sheaf.H.{1}
      ((Stacks.EtaleCohomology.extensionByZero.{0,0} C.j).obj ((etaleRestriction.{0,0} C.j).obj F)) t) := by
    apply complementCompactVanishing_of_binary
    let e := ((fourierStacksConstantCompactEquiv C.j (ZMod 2) t).trans
      (fourierStacksConstantCompactExtEquiv C.j (ZMod 2) t)).trans (complementCompactBinaryExt C.j t)
    let A := (constantSheaf (Spec (.of (Poly K n))).smallEtaleTopology (ModuleCat.{0} (ZMod 2))).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))
    have allm (m : ℕ) (hm : m = 2^(0+1)) : IsZero ((fourierCompactModuleFunctor C.j (ZMod m) t).obj
        ((constantSheaf (Spec (.of (Poly K n))).smallEtaleTopology (ModuleCat.{0} (ZMod m))).obj
          (ModuleCat.of (ZMod m) (ZMod m)))) := by
      subst m
      exact affineCell_compact_off K n 0 C t ht
    have zero : IsZero ((fourierCompactModuleFunctor C.j (ZMod 2) t).obj A) := allm 2 (by decide)
    have : Subsingleton (EtaleCompactSections.compactCohomology C.j A t) := ModuleCat.isZero_iff_subsingleton.mp zero
    exact e.surjective.subsingleton
  obtain ⟨inj,onto⟩ := closedRestriction_of_compactVanishing g C.j ranges F i (van i (by omega))
  obtain ⟨s,t,square⟩ := finiteConstantRestrictionSquare g m i
  constructor
  · intro x y he
    exact s.injective (inj ((square x).symm.trans ((congrArg t he).trans (square y))))
  · intro below y
    obtain ⟨x,hx⟩ := onto (van (i+1) (by omega)) (t y)
    exact ⟨s.symm x,t.injective (by rw [square, s.apply_symm_apply]; exact hx)⟩

/-- Restriction is an isomorphism in degrees strictly below 2n-1. -/
theorem affineCell_boundaryRestriction (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    (n : ℕ) (C : TauCeti.Compactification (Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* Poly K n))))
    {Z : Scheme.{0}} (g : Z ⟶ C.Xbar) [IsClosedImmersion g]
    (ranges : Set.range C.j.base = (Set.range g.base)ᶜ)
    (i a : ℕ) (low : i+1 < 2*n) : Function.Bijective (constantExtRestriction (ZMod (2^(a+1))) g i) :=
  let h := affineCell_boundaryComparison K n C g ranges i a (by omega)
  ⟨h.1, h.2 low⟩

end DimensionGrowth.Marmon
