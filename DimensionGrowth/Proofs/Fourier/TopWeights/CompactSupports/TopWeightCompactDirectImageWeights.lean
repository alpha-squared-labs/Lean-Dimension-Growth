/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticCompactWeights
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIAssembly
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonLaumonFibrePurity
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonLaumonDegeneration
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonBinaryCurvePurity

/-! Weil II 3.3 on the actual binary-adic higher compact direct image of
a lisse realizable mixed input. Proper base change and the absolute Weil II
bound on each geometric fibre apply in every relative dimension. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

/-- Frobenius at every closed point of the base has weights at most
`w+r` on the actual `Rʳg_! G`, uniformly in the dimension of the fibres. -/
theorem compactDirectImage_pointwiseWeights (B : BigEtaleSite.{0}) {k : Type} [Field k] [Fintype k]
    (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q) (hℓ : 2 ≠ p)
    (ι : ℚ_[2] →+* ℂ) (U W : B.Scheme) [IsNoetherian U.obj] [IsNoetherian W.obj] (g : U ⟶ W)
    [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)] [IsSeparated (B.inclusion.map g)]
    (jg : CompactificationOf (Over.mk (B.inclusion.map g))) (fW : W.obj ⟶ Spec (.of k)) [LocallyOfFiniteType fW]
    (G : LAdicSheaf.{0,1} B U 2) (w : ℤ) (hl : G.IsLisse)
    (hm : LAdicSheaf.IsPointwiseMixedOfWeightLE B U 2 (B.inclusion.map g ≫ fW) G (p ^ q) ι w)
    (hr : LAdicSheaf.IsIotaRealizable B U 2 (B.inclusion.map g ≫ fW) G ι) (r : ℕ) :
    LAdicSheaf.IsPointwiseMixedOfWeightLE B W 2 fW
      (Stacks.EtaleCohomology.LAdicSheaf.higherDirectImageShriekFamily B 2 g jg G r) (p ^ q) ι (w + r) := by
  have hstalk : LAdicSheaf.HigherDirectImageStalkInput (LAdicSheaf.higherDirectImageShriekFamily B 2) :=
    LAdicSheaf.higherDirectImageStalkInput_higherDirectImageShriek B 2 (lowerShriekConstructibilityInput B) (by
      intro S W _ _ a _ _ _ ja k₁ _ _ f₁ _ _ _ j₁ Ω _ _ p₁ e _ _ c
      exact LAdicSheaf.lerayFrobeniusComparison B 2 a ja f₁ j₁ Ω p₁ e c)
  have hfin := LAdicSheaf.finiteCompactSupportCohomologyInput B 2
  intro y z hz
  -- the residue field at `y`, a finite extension of degree `d` of `k`
  have : Finite (W.obj.residueField y.val) := finite_residueField fW y.val y.property
  let : Fintype (W.obj.residueField y.val) := Fintype.ofFinite _
  let : Algebra k (W.obj.residueField y.val) := (fieldToResidue fW y.val).hom.toAlgebra
  have : CharP (W.obj.residueField y.val) p :=
    charP_of_injective_algebraMap (algebraMap k (W.obj.residueField y.val)).injective p
  have hcardκ : Fintype.card (W.obj.residueField y.val) =
      p ^ (q * Module.finrank k (W.obj.residueField y.val)) := by
    rw [Module.card_eq_pow_finrank (K := k), hcard, pow_mul]
  -- the fibre `U_y` over `κ(y)`
  have hSpec : B.Contains (Spec (W.obj.residueField y.val)) :=
    Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit
      (W.obj.fromSpecResidueField y.val) W.property
  have hB : B.Contains ((B.inclusion.map g).fiber y.val) :=
    Scheme.size_pullback_lt _ _ U.property hSpec
  have : IsClosedImmersion ((B.inclusion.obj W).fromSpecResidueField y.val) :=
    isClosed_singleton_iff_isClosedImmersion.mp y.property
  have : IsClosedImmersion ((B.inclusion.map g).fiberι y.val) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
  have : LocallyOfFiniteType ((B.inclusion.map g).fiberToSpecResidueField y.val) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
  have : QuasiCompact ((B.inclusion.map g).fiberToSpecResidueField y.val) :=
    inferInstanceAs (QuasiCompact (pullback.snd _ _))
  have : IsSeparated ((B.inclusion.map g).fiberToSpecResidueField y.val) :=
    inferInstanceAs (IsSeparated (pullback.snd _ _))
  have : IsNoetherian ((B.inclusion.map g).fiber y.val) :=
    isNoetherian_of_locallyOfFiniteType_over_field (k := W.obj.residueField y.val)
      ((B.inclusion.map g).fiberToSpecResidueField y.val)
  let Fb : B.Scheme := B.obj ((B.inclusion.map g).fiber y.val) hB
  have : IsNoetherian Fb.obj := ‹IsNoetherian ((B.inclusion.map g).fiber y.val)›
  let ιF : Fb ⟶ U := ObjectProperty.homMk ((B.inclusion.map g).fiberι y.val)
  have : IsClosedImmersion (B.inclusion.map ιF) :=
    ‹IsClosedImmersion ((B.inclusion.map g).fiberι y.val)›
  have hcl : ∀ x : closedPoints Fb.obj, (B.inclusion.map ιF).base x.val ∈ closedPoints U.obj :=
    mem_closedPoints_of_isClosedImmersion (B.inclusion.map ιF)
  -- the restriction of `G` to the fibre is lisse, mixed over `κ(y)` and realizable
  have heq : B.inclusion.map ιF ≫ B.inclusion.map g ≫ fW =
      (B.inclusion.map g).fiberToSpecResidueField y.val ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (W.obj.residueField y.val))) := by
    change (B.inclusion.map g).fiberι y.val ≫ B.inclusion.map g ≫ fW = _
    rw [Scheme.Hom.fiber_fac_assoc, fromSpecResidueField_comp_eq_specMap_algebraMap]
    rfl
  have : LocallyOfFiniteType (B.inclusion.map ιF) :=
    AlgebraicGeometry.instLocallyOfFiniteTypeOfIsClosedImmersion _
  have : LocallyOfFiniteType (B.inclusion.map g ≫ fW) :=
    locallyOfFiniteType_comp (B.inclusion.map g) fW
  have : LocallyOfFiniteType ((B.inclusion.map g).fiberToSpecResidueField y.val ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (W.obj.residueField y.val)))) := by
    rw [← heq]
    exact locallyOfFiniteType_comp (B.inclusion.map ιF) (B.inclusion.map g ≫ fW)
  have hmF := (LAdicSheaf.IsPointwiseMixedOfWeightLE.inverseImage U 2 ιF (B.inclusion.map g ≫ fW)
    hm hcl).congr
    heq
  have hmκ := LAdicSheaf.IsPointwiseMixedOfWeightLE.of_comp_specMap B Fb 2
    (k' := W.obj.residueField y.val)
    ((B.inclusion.map g).fiberToSpecResidueField y.val) hmF
  rw [← pow_mul] at hmκ
  have hrF : LAdicSheaf.IsIotaRealizable (k := W.obj.residueField y.val) B Fb 2
      ((B.inclusion.map g).fiberToSpecResidueField y.val)
      (LAdicSheaf.inverseImage ιF G) ι :=
    LAdicSheaf.IsIotaRealizable.inverseImage 2 (B.inclusion.map g ≫ fW) ιF hr hcl
  have hSF := LAdicSheaf.satisfiesWeightBound_of_laumonInputs Marmon.laumonFibrePurity Marmon.laumonDegeneration
    (Marmon.geometricBinaryCurvePurity B) (AlgebraicClosure (W.obj.residueField y.val)) p
    (q * Module.finrank k (W.obj.residueField y.val)) hcardκ hℓ ι Fb ((B.inclusion.map g).fiberToSpecResidueField y.val)
  obtain ⟨jw, hjw⟩ := hstalk k U W g jg fW y hB (AlgebraicClosure (W.obj.residueField y.val)) p
    (q * Module.finrank k (W.obj.residueField y.val)) hcardκ
  have := (hfin (W.obj.residueField y.val) (AlgebraicClosure (W.obj.residueField y.val)) p
    (q * Module.finrank k (W.obj.residueField y.val)) hcardκ hℓ Fb
    ((B.inclusion.map g).fiberToSpecResidueField y.val)
    jw (LAdicSheaf.inverseImage ιF G) r).1
  have hbound := hSF jw (LAdicSheaf.inverseImage ιF G) w (hl.inverseImage ιF) hmκ hrF r
  obtain ⟨w', hw', hz'⟩ := hbound z (by rw [← hjw G r]; exact hz)
  refine ⟨w', hw', ?_⟩
  rw [hz']
  change ((p ^ (q * Module.finrank k (W.obj.residueField y.val)) : ℕ) : ℝ) ^ ((w' : ℝ) / 2) =
    ((p ^ q : ℕ) : ℝ) ^ (((Module.finrank k (W.obj.residueField y.val) : ℤ) * w' : ℝ) / 2)
  rw [pow_mul]
  push_cast
  rw [← Real.rpow_natCast ((p : ℝ) ^ q), ← Real.rpow_mul (by positivity)]
  ring_nf

end DimensionGrowth
