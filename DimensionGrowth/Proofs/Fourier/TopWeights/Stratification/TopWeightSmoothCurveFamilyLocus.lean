/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightCompactDirectImageWeights
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveCompactFibreMultiplicity
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonBinaryCurvePurity

/-! A single nonempty open for all compact direct images of a smooth
affine curve family. They are lisse, realizable and pointwise mixed on
every open of this locus, with the Weil II bound in each degree. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 750000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

private theorem openLift {B : BigEtaleSite.{0}} {V W Y : B.Scheme} (j : V ⟶ W) (h : Y ⟶ W)
    [IsOpenImmersion (B.inclusion.map j)] [IsOpenImmersion (B.inclusion.map h)]
    (sub : Set.range (B.inclusion.map j).base ⊆ Set.range (B.inclusion.map h).base) :
    ∃ v : V ⟶ Y, IsOpenImmersion (B.inclusion.map v) ∧ B.inclusion.map (v ≫ h) = B.inclusion.map j := by
  let v : V ⟶ Y := ObjectProperty.homMk (IsOpenImmersion.lift (B.inclusion.map h) (B.inclusion.map j) sub)
  have eq : B.inclusion.map v ≫ B.inclusion.map h = B.inclusion.map j := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (B.inclusion.map v ≫ B.inclusion.map h) := eq ▸ inferInstance
  exact ⟨v,IsOpenImmersion.of_comp _ (B.inclusion.map h),(B.inclusion.map_comp _ _).trans eq⟩

/-- On an irreducible reduced arithmetic base, a nonempty open works
simultaneously for all `Rʳg_!G` and every further open base change of a
smooth affine family of curves. -/
theorem smoothCurveFamily_genericWeightLocus (B : BigEtaleSite.{0}) {k : Type} [Field k] [Fintype k]
    (p n : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p^n) (hp : 2 ≠ p) (ι : ℚ_[2] →+* ℂ)
    (X W : B.Scheme) [IsNoetherian X.obj] [IsNoetherian W.obj] [IsReduced W.obj] [IrreducibleSpace W.obj]
    [Nonempty X.obj] (g : X ⟶ W) [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
    [IsSeparated (B.inclusion.map g)] [SmoothOfRelativeDimension 1 (B.inclusion.map g)] [IsAffineHom (B.inclusion.map g)]
    (f : W.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (G : LAdicSheaf.{0,1} B X 2) (w : ℤ) (hl : G.IsLisse)
    (hm : LAdicSheaf.IsPointwiseMixedOfWeightLE B X 2 (B.inclusion.map g ≫ f) G (p^n) ι w)
    (hr : LAdicSheaf.IsIotaRealizable B X 2 (B.inclusion.map g ≫ f) G ι) :
    ∃ O : W.obj.Opens, (O : Set W.obj).Nonempty ∧
      ∀ (V Y : B.Scheme) [IsNoetherian V.obj] [IsNoetherian Y.obj] (j : V ⟶ W) [IsOpenImmersion (B.inclusion.map j)],
        Set.range (B.inclusion.map j).base ⊆ (O : Set W.obj) → ∀ (u : Y ⟶ X) (g' : Y ⟶ V) [LocallyOfFiniteType (B.inclusion.map g')]
        [QuasiCompact (B.inclusion.map g')] [IsSeparated (B.inclusion.map g')]
        (J : CompactificationOf (Over.mk (B.inclusion.map g'))),
        IsPullback (B.inclusion.map u) (B.inclusion.map g') (B.inclusion.map g) (B.inclusion.map j) → ∀ r : ℕ,
        let R := LAdicSheaf.higherDirectImageShriekFamily B 2 g' J (LAdicSheaf.inverseImage u G) r
        R.IsLisse ∧ LAdicSheaf.IsIotaRealizable B V 2 (B.inclusion.map j ≫ f) R ι ∧
          LAdicSheaf.IsPointwiseMixedOfWeightLE B V 2 (B.inclusion.map j ≫ f) R (p^n) ι (w+r) := by
  have ls := LAdicSheaf.higherDirectImageLisseLocusInput_higherDirectImageShriek B 2 (lowerShriekConstructibilityInput B)
  have bc : LAdicSheaf.HigherDirectImageStalkInput (LAdicSheaf.higherDirectImageShriekFamily B 2) :=
    LAdicSheaf.higherDirectImageStalkInput_higherDirectImageShriek B 2 (lowerShriekConstructibilityInput B) (by
      intro S Z _ _ h _ _ _ j k₁ _ _ f₁ _ _ _ j₁ Ω _ _ p₁ q₁ _ _ c
      exact LAdicSheaf.lerayFrobeniusComparison B 2 h j f₁ j₁ Ω p₁ q₁ c)
  have re := LAdicSheaf.higherDirectImageRealizableInput _ bc ls lisseCurveTraceFormulaInput
    (LAdicSheaf.higherDirectImageTopRealizableInput_higherDirectImageShriekFamily (lowerShriekConstructibilityInput B)
      (LAdicSheaf.higherDirectImageTopGysinMorphismInput_of_purity B 2 (Marmon.geometricBinaryCurvePurity B)))
  obtain ⟨V₁,j₁,o₁,⟨x₁⟩,lisse⟩ := ls X W g G hl ⟨(B.inclusion.map g).base (Classical.arbitrary X.obj)⟩
  obtain ⟨V₂,j₂,o₂,⟨x₂⟩,real⟩ := re k p n hcard hp (p^n) ι X W g f G w hl hm hr inferInstance inferInstance
  let O₁ := (B.inclusion.map j₁).opensRange
  let O₂ := (B.inclusion.map j₂).opensRange
  have : PreirreducibleSpace ↥(B.inclusion.obj W) := inferInstanceAs (PreirreducibleSpace W.obj)
  refine ⟨O₁ ⊓ O₂,nonempty_preirreducible_inter O₁.isOpen O₂.isOpen ⟨_,Set.mem_range_self x₁⟩ ⟨_,Set.mem_range_self x₂⟩,?_⟩
  intro V Y _ _ j _ inside u g' _ _ _ J square r
  obtain ⟨a,oa,ea⟩ := openLift j j₁ (fun _ h ↦ (inside h).1)
  obtain ⟨b,ob,eb⟩ := openLift j j₂ (fun _ h ↦ (inside h).2)
  refine ⟨lisse V Y a u g' J oa (ea ▸ square) r,real V Y b u g' J ob (eb ▸ square) _ r,?_⟩
  have : IsOpenImmersion (B.inclusion.map u) := MorphismProperty.of_isPullback square.flip inferInstance
  have closed := mem_closedPoints_of_isOpenImmersion (B.inclusion.map u) (B.inclusion.map g ≫ f)
  have eq : B.inclusion.map u ≫ B.inclusion.map g ≫ f = B.inclusion.map g' ≫ B.inclusion.map j ≫ f := by
    rw [← Category.assoc,square.w,Category.assoc]
  apply compactDirectImage_pointwiseWeights B p n hcard hp ι Y V g' J _ _ w (hl.inverseImage u)
  · exact (LAdicSheaf.IsPointwiseMixedOfWeightLE.inverseImage X 2 u (B.inclusion.map g ≫ f) hm closed).congr eq
  · exact LAdicSheaf.IsIotaRealizable.inverseImage 2 (B.inclusion.map g ≫ f) u hr closed

end DimensionGrowth
