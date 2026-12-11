/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilTerminalMonomialBoundary

/-! Boundary intersections in a hypersurface chart where the original
spatial coordinate pulls back to a monomial in the two toric coordinates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A] (I : Ideal A) (V : (Spec (.of (A ⧸ I))).Opens)

/-- The inverse image of the spatial affine chart inside the terminal chart. -/
abbrev terminalSpatialOpen (x y : A) (a b : ℕ) : V.toScheme.Opens :=
  V.ι ⁻¹ᵁ PrimeSpectrum.basicOpen (Ideal.Quotient.mk I (x^a*y^b))

private theorem terminalAxisComplement (x : A) (a : ℕ) :
    (V.ι ⁻¹ᵁ PrimeSpectrum.basicOpen (Ideal.Quotient.mk I (x^a))).compl =
      if a = 0 then ⊥ else (terminalFaceSheaf I V (Ideal.span {x})).support := by
  split_ifs with h
  · subst a
    rw [pow_zero,map_one,PrimeSpectrum.basicOpen_one]
    apply SetLike.coe_injective
    exact Set.compl_univ
  · rw [map_pow,PrimeSpectrum.basicOpen_pow _ _ (Nat.pos_of_ne_zero h),terminalFaceSheaf_axisSupport]

/-- On the good-parameter open and on any further Jacobian neighbourhood,
the reduced boundary ideal is the intersection of the radical axis ideals
corresponding to the nonzero exponents of the original spatial coordinate. -/
theorem terminalSpatialBoundaryIdeal (x y : A) (a b : ℕ) :
    Scheme.IdealSheafData.vanishingIdeal (terminalSpatialOpen I V x y a b).compl =
      (if a = 0 then ⊤ else (terminalFaceSheaf I V (Ideal.span {x})).radical) ⊓
      (if b = 0 then ⊤ else (terminalFaceSheaf I V (Ideal.span {y})).radical) := by
  have eq : (terminalSpatialOpen I V x y a b).compl =
      (V.ι ⁻¹ᵁ PrimeSpectrum.basicOpen (Ideal.Quotient.mk I (x^a))).compl ⊔
      (V.ι ⁻¹ᵁ PrimeSpectrum.basicOpen (Ideal.Quotient.mk I (y^b))).compl := by
    rw [terminalSpatialOpen,map_mul,PrimeSpectrum.basicOpen_mul,Scheme.Hom.preimage_inf]
    apply SetLike.coe_injective
    exact Set.compl_inter _ _
  rw [eq,Scheme.IdealSheafData.vanishingIdeal_sup,terminalAxisComplement,terminalAxisComplement]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp only [ha,hb,ite_true,ite_false,Scheme.IdealSheafData.vanishingIdeal_bot,
      Scheme.IdealSheafData.vanishingIdeal_support]

/-- Smooth affine models of the visible axes and their scheme-theoretic
intersection imply every canonical reduced-boundary test. The two-axis
model is the single quotient A/(I+(x,y)), even when both faces occur. -/
theorem terminalSpatialBoundarySums {k : Type} [Field k] {S : Scheme}
    (f : V.toScheme ⟶ S) (p : S ⟶ Spec (.of k)) [Smooth f] [Smooth p]
    (x y : A) (a b : ℕ)
    (hx : a ≠ 0 → Smooth (((terminalFaceImmersion I (Ideal.span {x})) ∣_ V) ≫ f))
    (hy : b ≠ 0 → Smooth (((terminalFaceImmersion I (Ideal.span {y})) ∣_ V) ≫ f))
    (hxy : a ≠ 0 → b ≠ 0 → Smooth (((terminalFaceImmersion I (Ideal.span {x,y})) ∣_ V) ≫ f)) :
    smoothBoundarySums (terminalSpatialOpen I V x y a b) f := by
  let U := terminalSpatialOpen I V x y a b
  let D := terminalFaceSheaf I V (Ideal.span {x})
  let E := terminalFaceSheaf I V (Ideal.span {y})
  have red (H : V.toScheme.IdealSheafData) (sm : Smooth (H.subschemeι ≫ f)) : H.radical = H := by
    have : IsReduced H.subscheme := isReduced_of_smooth ((H.subschemeι ≫ f) ≫ p)
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    exact (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme H H.support rfl).symm
  have eq := terminalSpatialBoundaryIdeal I V x y a b
  change Scheme.IdealSheafData.vanishingIdeal U.compl =
    (if a = 0 then ⊤ else D.radical) ⊓ (if b = 0 then ⊤ else E.radical) at eq
  change smoothBoundarySums U f
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · classical
      have full : U = ⊤ := by
        unfold U terminalSpatialOpen
        rw [ha,hb,pow_zero,pow_zero,mul_one,map_one,PrimeSpectrum.basicOpen_one]
        rfl
      rw [full]
      intro t
      have empty : t = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i _
        obtain ⟨z,-⟩ := i.property.1.nonempty
        exact z.property (Set.mem_univ _)
      rw [empty,Finset.sup_empty]
      infer_instance
    · have sm := terminalFaceSheaf_smooth I V f _ (hy hb)
      apply smoothBoundarySums_of_smooth_complement U f p
      simp only [ha,hb,ite_true,ite_false,top_inf_eq,red E sm] at eq
      rwa [eq]
  · have sm := terminalFaceSheaf_smooth I V f _ (hx ha)
    by_cases hb : b = 0
    · apply smoothBoundarySums_of_smooth_complement U f p
      simp only [ha,hb,ite_true,ite_false,inf_top_eq,red D sm] at eq
      rwa [eq]
    · have sm' := terminalFaceSheaf_smooth I V f _ (hy hb)
      apply smoothBoundarySums_of_two_smooth_divisors U f p D E _ sm sm'
      · change Smooth (((terminalFaceSheaf I V (Ideal.span {x})) ⊔
          (terminalFaceSheaf I V (Ideal.span {y}))).subschemeι ≫ f)
        rw [← terminalFaceSheaf_sup,← Ideal.span_insert]
        exact terminalFaceSheaf_smooth I V f _ (hxy ha hb)
      · change ((terminalSpatialOpen I V x y a b).compl : Set V.toScheme) = _
        rw [terminalSpatialOpen,map_mul,map_pow,map_pow,PrimeSpectrum.basicOpen_mul,
          PrimeSpectrum.basicOpen_pow _ _ (Nat.pos_of_ne_zero ha),
          PrimeSpectrum.basicOpen_pow _ _ (Nat.pos_of_ne_zero hb),Scheme.Hom.preimage_inf]
        dsimp only [D,E]
        rw [terminalFaceSheaf_axisSupport,terminalFaceSheaf_axisSupport]
        exact Set.compl_inter _ _

end DimensionGrowth.WeilDeformation
