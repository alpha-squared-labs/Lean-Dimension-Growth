/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedAllPrecisionOpen
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyInverseImage
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DelignePositivePermutationCoefficients
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuotientScalarsLocallyConstant

/-! Local constancy on a common base open of the actual positive compact
rows over the infinite character order, preserved on every subopen. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier DimensionGrowth.Fourier KummerSign
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 490000
attribute [local instance] HasDerivedCategory.standard
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : A) (et : Algebra.Etale A (Cover u))
    (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A))) (W : B.Scheme)
    [IsNoetherian W.obj] [IsReduced W.obj] [IrreducibleSpace W.obj]
    (g : Spec (.of A) ⟶ W.obj) [IsSeparated g] [LocallyOfFinitePresentation g] [QuasiCompact g]
    (J : CompactificationOf (Over.mk g))
local notation "O" => ↥(characterOrder ι ψ)
local notation "P" => signedPrecisionDiagram ι ψ u et r
local notation "row" i:arg => positivePrecision ⋙ (P) ⋙ lowerShriekHomology (O) g J (i)
local notation "q" n:arg => Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^((n:ℕ)+1))
local notation "H" n:arg i:arg => signedOrderCompactCohomology u et r B W g J ι ψ n i

include hA in
/-- On every open mapping into one common dense open, all degrees and
all positive precision rows of the signed order diagram are lisse. -/
theorem signedCompactOrder_genericLisse (unit : IsUnit u) (odd : ringChar k ≠ 2) :
    ∃ V : W.obj.Opens, (V : Set W.obj).Nonempty ∧
      ∀ {Z : Scheme.{0}} (v : Z ⟶ W.obj), Set.range v.base ⊆ (V : Set W.obj) →
        ∀ (i : ℤ) (n : ℕᵒᵖ), IsFiniteTypeLocallyConstant (O) Z.smallEtaleTopology
          ((etaleModuleInverseImage (O) v).obj ((row i).obj n)) := by
  have η : genericPoint W.obj ∈ genericPoints W.obj := by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _
  obtain ⟨V,hη,levels⟩ := signedOrder_allPrecisionsGenericOpen ι ψ u et r B W g J hA unit odd η
  refine ⟨V,⟨_,hη⟩,?_⟩
  intro Z v inside i d
  let n := d.unop
  let p := IsOpenImmersion.lift V.ι v (by rwa [Scheme.Opens.range_ι])
  have fac : p ≫ V.ι = v := IsOpenImmersion.lift_fac _ _ _
  let H₀ := (H n i)
  let h := signedPrecision_compactIso ι ψ u et r B W g J n i
  let c := (etaleModuleInverseImage (O) V.ι).mapIso h ≪≫ (etaleModuleInverseImageRestrictScalars (q n) V.ι).app H₀
  have loc := (Stacks.ModuleSheaf.isFiniteTypeLocallyConstantModuleSheaf_restrictQuotientScalars_iff.{0,0,1,0}
    V.toScheme.smallEtaleTopology (O) _ _).mpr (levels n i)
  let S := IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} V.toScheme.smallEtaleTopology (O)
  have onV := ObjectProperty.prop_of_iso S c.symm loc
  let Zprop := IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} Z.smallEtaleTopology (O)
  rw [← fac]
  exact ObjectProperty.prop_of_iso Zprop ((etaleModuleInverseImageCompIso (O) p V.ι).app _).symm
    (isFiniteTypeLocallyConstant_etaleModuleInverseImage p (O) _ onV)

end DimensionGrowth.Deligne
