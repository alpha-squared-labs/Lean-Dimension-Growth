/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputAxisSpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSharpBox
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.NumberFieldPrimeEstimates

/-! The same marked geometric system controls the effective quotient at
the large prime and the projective count in all original coordinates. -/
public noncomputable section
open Module MvPolynomial NumberField
namespace DimensionGrowth

/-- Coefficient tests and the effective nonopposite table suffice for
the sharp six-output estimate at all original heights and vertices. -/
theorem sixOutput_singleLine_sharp_of_systemTests
    (system : (k : Type) → [Field k] → NormalForms k 4 6 → Prop)
    (inside : ∀ (k : Type) [Field k] [IsAlgClosed k] (M : NormalForms k 4 6), system k M →
      singleLine M.base ∧ M.genericallyFinite ∧ ∀ y ≠ 0, affineDim (M.fiber y) ≤ 1)
    (tests : NormalSystemTests 4 6 system) (table : SingleLineEffectiveRowsOn 6 system)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ geomNormal F 4 6 (system (Alg K))) := by
  by_cases room : 10 ≤ n
  swap
  · refine ⟨1,one_pos,?_⟩
    rintro F _ _ _ ⟨M,⟨L,onto,_⟩,_⟩
    exact (room (by simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_surjective onto)).elim
  obtain ⟨c,pos,_,_,p,B₀,box⟩ := singleLine_systemGoodPrimeBox 6 (by decide) system inside table K n room
  apply sharp_of_scaledIntegralBoxes K n _ (fun geo nz model ↦ geomNormal_cubic_scale geo.1 nz model)
  apply cubicIntegralBox_of_residueEstimate (goodReduction_of_primeIdealEstimates numberFieldPrimeEstimates)
    K n p (fun k _ G ↦ geomNormal G 4 6 (system (Alg k))) (4/5) (6/5) (by norm_num) (by norm_num)
  · obtain ⟨D,certificate⟩ := normalPresentation_systemCertificate K n 4 6 system tests
    refine ⟨D,?_⟩
    rintro F T big hom width g geo ⟨M,model,marked⟩
    obtain ⟨z,nz,size,keep⟩ := certificate F T big hom width geo M model
    refine ⟨z,nz,size,?_⟩
    intro l _ ρ good
    obtain ⟨integral,_,N,present,_,transfer⟩ := keep l ρ good
    exact ⟨integral,N,present,transfer marked⟩
  · refine ⟨c,pos,B₀,?_⟩
    intro B high P J small big apart
    let : J.IsMaximal := big.2.1.isMaximal big.1
    let _ := Ideal.Quotient.field J
    intro F hom nz char G geo model
    exact box B high P J small big apart F hom nz char geo model (Or.inl (by decide))

/-- The effective nonopposite table for the marked six-output family
gives its sharp count over every fixed number field, at every height and
with any number of original vertex coordinates. -/
theorem sixOutput_cubicAxis_sharp_of_rows (ordinary : SixOutputCubicAxisRows)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ geomNormal F 4 6 sixOutputCubicAxisSystem) := by
  apply sixOutput_singleLine_sharp_of_systemTests (fun _ _ ↦ sixOutputCubicAxisSystem)
    (fun _ _ _ _ m ↦ ⟨m.1,m.2.1,m.2.2.1⟩) sixOutput_cubicAxis_systemTests _ K n
  obtain ⟨p,z,b,T,C,pos,cost,rows⟩ := ordinary
  refine ⟨p,z,b,T,C,pos,fun a ha ↦ ?_,rows⟩
  convert cost a ha using 1
  norm_num

end DimensionGrowth
