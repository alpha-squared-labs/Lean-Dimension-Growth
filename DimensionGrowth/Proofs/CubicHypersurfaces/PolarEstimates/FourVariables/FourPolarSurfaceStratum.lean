/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarBoundedGraph
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarResidueGraphs
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarIsolatedFourSum
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSurfaceBadOffsets
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSliceGeometry
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! The third the polar pencil estimates in singular codimension four displacement stratum on the
original number-field box. Good four-variable slices cost B^(7/5); the hypersurface of bad offsets
pays B^(12/5) per slice at the same prime. -/

public noncomputable section
open MvPolynomial Matrix NumberField Module Filter
open scoped Classical Topology
namespace DimensionGrowth

private theorem fourPolar_surfaceOffsetEstimates (sections : Claim.allGeometricSections)
    (marmon : Claim.affineCompleteIntersection) (weil : Claim.smoothLeadingFormSum)
    (budget : Claim.arithmeticDisplacementBudget) (K : Type) [Field K] [NumberField K]
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) :
    FourPolarOffsetEstimates K 4 true (7/5) (12/5) b := by
  intro u w P po hw cut M mo
  obtain ⟨g,gp,p,B₁,good⟩ := fourPolar_isolatedFour_originalSum sections marmon weil budget K b w M mo
  obtain ⟨e,ep,B₂,bad⟩ := fourPolar_badSurface_originalSum marmon K b u w hw P po cut
  refine ⟨g,gp,e,ep,p,max B₁ B₂,?_⟩
  intro B high t tp vol I J small big distinct
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ large prime a f ψ nontriv ad fd smooth dim sing h shift l
  refine ⟨bad B ((le_max_right ..).trans high) t tp vol J big prime a f ad fd dim sing ψ h l,?_⟩
  rintro ⟨Q,H,hQ,hH,proj,model⟩
  exact good B ((le_max_left ..).trans high) t tp vol I J small big distinct large prime a f Q H ψ nontriv
    ad fd smooth hQ hH proj.1 proj.2 model h shift l

/-- Uniform B^(n−13/5) for every original displacement satisfying the
third row's two dimension tests and regularity condition. -/
theorem fourPolar_thirdRow (sections : Claim.allGeometricSections) (marmon : Claim.affineCompleteIntersection)
    (weil : Claim.smoothLeadingFormSum) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n b : ℕ) (ambient : n=b+6) :
    ∃ C ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K))
      (_small : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), J.absNorm.Prime → I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n), F.IsHomogeneous 3 → let red := Ideal.Quotient.mk J
      let G := geometric (map red F)
      dimAtMost (singularCone G) (b+1:ℕ) → ∀ h∈shiftPool (K:=K) n I B,
        fourPolarSliceGeometry G b (algebraMap _ _ ∘ (red ∘ h)) 2 → |corr F J B h|≤C*B^((n:ℝ)-13/5) := by
  have size : n=4+((b+1)+1) := by omega
  clear ambient
  subst n
  obtain ⟨D,d,p,graph⟩ := fourPolar_residueGraph_of_tests true 4 (b+1) (by
    obtain ⟨D,d,choose⟩ := fourPolar_simultaneousIsolatedGraphs 3 (b+1) (by decide)
    exact ⟨D,d,fun k _ _ ch q f Q F hq hf hQ hF fs inf proj common ↦
      choose k ch q f Q F hq hf hQ hF fs inf proj (common rfl)⟩)
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨C,cp,q,B₁,estimate⟩ := fourPolar_boundedGraphCorrelation K 4 (b+1) D d true (7/5) (12/5)
    (by norm_num) basis 1 le_rfl (fourPolar_surfaceOffsetEstimates sections marmon weil budget K basis)
  obtain ⟨B₂,threshold⟩ := eventually_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5)).eventually_gt_atTop (max p q:ℕ))
  refine ⟨C,cp,max B₁ B₂,?_⟩
  intro B high I J small big prime distinct
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  let k := 𝓞 K ⧸ J
  have card : Fintype.card k=J.absNorm := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  have char : ringChar k=Fintype.card k := ringChar.eq_iff.mpr
    ((CharP.charP_iff_prime_eq_zero (card.symm ▸ prime)).mpr (Nat.cast_card_eq_zero k))
  have highChar : max p q<ringChar k := by
    rw [char,card]
    exact_mod_cast (threshold B ((le_max_right ..).trans high)).trans_le big.2.2.1
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nontriv : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  intro F hom red G size h inside geometry
  have extended : dimAtMost (singularCone G) ((b+1)+1:ℕ) :=
    dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost size).trans (by exact_mod_cast Nat.le_succ (b+1)))
  obtain ⟨W,nf,nq,smooth,dim,clean,E,ne,de,offset⟩ := graph k ((le_max_left ..).trans_lt highChar)
    (map red F) (red ∘ h) (hom.map _) extended (by simpa [fourPolarSliceGeometry,Nat.add_assoc] using geometry.2.1)
    (by simpa [fourPolarSliceGeometry,Nat.add_assoc] using geometry.1)
    (fun _ ↦ geometry.2.2 (Or.inr rfl))
  have shift (i) : h i∈I ∧ integralWidth (h i:K) (1*B) := ⟨inside.1 i,inside.2.1 i,fun v ↦ by
    simpa using inside.2.2 i v⟩
  have bound := estimate B ((le_max_left ..).trans high) I J small big distinct ((le_max_right ..).trans_lt highChar) char.symm
    ψ nontriv F hom h shift W nf nq smooth dim clean E ne de offset
  have exponent : ((4+((b+1)+1):ℕ):ℝ)-13/5=(((b+1)+1:ℕ):ℝ)+7/5 := by push_cast;ring
  rw [exponent]
  exact bound

end DimensionGrowth
