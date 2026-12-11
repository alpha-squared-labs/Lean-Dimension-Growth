/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierSharedOrderSystems
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierOrdinaryAssembly

/-! All nontrivial characters act on one rational category with one middle
subcategory. A comparison with the prescribed étale complexes can therefore
use a single realization map before any character is chosen. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (m : ℕ) (ι : Coeff →+* ℂ)
    (B : BigEtaleSite.{0}) (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "O" => commonBinaryOrder k ι
local notation "D" => FiniteBinaryOrder.rational k m (O)
local notation "U" t:arg => FiniteBinaryOrder.upper k m (O) t
local notation "M" => FiniteBinaryOrder.middle k m (O)
local notation "s" => sharedRationalOrderEquivalence m ι ψ nt
local notation "T" => originalOrderRationalEquivalence k m B ι ψ j odd nt

/-- Conjugate the normalized transform by the canonical comparison of lattice
categories. The domain and codomain are independent of the additive character. -/
@[expose] def commonOrderFourierEquivalence : (D) ≌ (D) := (s).symm.trans ((T).trans (s))

local notation "F" => commonOrderFourierEquivalence k m ι B j ψ odd nt

/-- Each nontrivial character preserves the same geometric upper predicates. -/
theorem commonOrderFourier_upper_iff (Y : (D)) (t : ℤ) : (U t) ((F).functor.obj Y) ↔ (U t) Y := by
  let X := (s).inverse.obj Y
  let c := sharedRationalOrderEquivalence_support m ι ψ nt
  exact ((c ((T).functor.obj X)).1 t).trans
    ((rationalOrderUpper_transform_iff k m B ι ψ j odd nt X t).trans
      (((c X).1 t).symm.trans ((U t).prop_iff_of_iso ((s).counitIso.app Y))))

/-- The fixed middle subcategory is preserved in both directions. -/
theorem commonOrderFourier_middle_iff (Y : (D)) : (M) ((F).functor.obj Y) ↔ (M) Y := by
  let X := (s).inverse.obj Y
  let c := sharedRationalOrderEquivalence_support m ι ψ nt
  have b : rationalOrderSupportMiddle k m ι ψ ((T).functor.obj X) ↔ rationalOrderSupportMiddle k m ι ψ X :=
    and_congr (rationalOrderUpper_transform_iff k m B ι ψ j odd nt X 0)
      (rationalOrderLower_transform_iff k m B ι ψ j odd nt X 0)
  exact (c ((T).functor.obj X)).2.trans (b.trans ((c X).2.symm.trans ((M).prop_iff_of_iso ((s).counitIso.app Y))))

/-- All these transforms act by equivalences on the same middle subcategory. -/
@[expose] def commonOrderFourierMiddleEquivalence : (M).FullSubcategory ≌ (M).FullSubcategory := by
  apply (F).congrFullSubcategory
  funext X
  exact propext (commonOrderFourier_middle_iff k m ι B j ψ odd nt X)

theorem commonOrderFourierMiddle_simple_iff (X : (M).FullSubcategory) :
    Simple ((commonOrderFourierMiddleEquivalence k m ι B j ψ odd nt).functor.obj X) ↔ Simple X :=
  simple_obj_iff _ X

/-- Comparison data on the shared étale objects. Neither the realization nor
the middle and simple predicates depend on the choice of character. -/
structure CommonOrderRealization (H : EtaleData) where
  site : BigEtaleSite.{0}
  compactification : CompactificationOf (Over.mk (fourierVectorBase k m))
  realize : H.complex k m → (D)
  middle : ∀ L, H.perverse L ↔ (M) (realize L)
  simple : ∀ L, H.simplePerverse L ↔ ∃ h : (M) (realize L),
    Simple (⟨realize L,h⟩ : (M).FullSubcategory)
  comparison : ∀ (χ : AddChar k ℂ) (hodd : ringChar k ≠ 2) (hnt : χ ≠ 1) L,
    realize (H.fourier χ L) ≅
      (commonOrderFourierEquivalence k m ι site compactification χ hodd hnt).functor.obj (realize L)

include odd nt in
/-- The shared predicates are preserved once their single realization and its
comparison with the normalized transforms are identified. -/
theorem CommonOrderRealization.preserves {H : EtaleData} (N : CommonOrderRealization k m ι H) (L : H.complex k m) :
    (H.perverse L → H.perverse (H.fourier ψ L)) ∧ (H.simplePerverse L → H.simplePerverse (H.fourier ψ L)) := by
  let G := commonOrderFourierMiddleEquivalence k m ι N.site N.compactification ψ odd nt
  let e := N.comparison ψ odd nt L
  have image (h : (M) (N.realize L)) : (M) (N.realize (H.fourier ψ L)) :=
    (M).prop_of_iso e.symm (G.functor.obj ⟨_,h⟩).property
  refine ⟨(N.middle _).mpr ∘ image ∘ (N.middle _).mp,?_⟩
  intro h
  obtain ⟨hL,hs⟩ := (N.simple L).mp h
  have := simple_obj G.functor (⟨_,hL⟩ : (M).FullSubcategory)
  exact (N.simple _).mpr ⟨image hL, Simple.of_iso (Y := G.functor.obj ⟨_,hL⟩) ((M).isoMk e)⟩

/-- The complete FOURIER statement on the same geometric-rank realization,
using the fixed-order model for its third clause. -/
theorem perverseFourierInput_of_commonOrderRealizations (base : EtaleData) (emb : Coeff →+* ℂ)
    (dense : GenericLisseModels (base.withGeometricRanks emb))
    (shared : ∀ (K : Type) [Field K] [Fintype K] (a : ℕ), ringChar K ≠ 2 →
      Nonempty (CommonOrderRealization K a emb (base.withGeometricRanks emb)))
    (curves : IntegralCurveDescentModels (base.withGeometricRanks emb)) :
    Claim.perverseFourierInput (base.withGeometricRanks emb) := by
  let E := base.withGeometricRanks emb
  refine ⟨uniformStrata_of_generic E (genericLissePieces_of_models E dense),?_,?_,
    fun _ _ _ _ L odd ↦ curveFormula_of_monodromyModels (monodromyModels_of_descentModels curves) L odd⟩
  · intro K _ _ p n a twist χ odd ⟨b,size⟩ fib nt z e d dim
    exact twist.weightedDomain_rankCodimension size z base emb χ odd nt fib e d dim
  · intro K _ _ a χ L odd nt
    obtain ⟨N⟩ := shared K a odd
    exact CommonOrderRealization.preserves K a emb χ odd nt N L

end DimensionGrowth.Fourier
