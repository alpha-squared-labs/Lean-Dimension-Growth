/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointModels
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryTernaryResidual
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalImageRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.SmallCubicCones
public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpaceNormalModel
import Mathlib.Algebra.MvPolynomial.Funext

/-! The initial reduction for a single base line with surface image. At six or more outputs
generic finiteness follows already from any six independent quadrics containing the given line.
Thus the four-output sharp estimate implies the epsilon estimate using
`Claim.lineAndIsolatedPoints` and `Claim.fiveOutputsOneLine`. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [CharZero k] {f : ℕ}

/-- A base line prevents any six selected independent quadrics from
factoring through the complete ternary Veronese map. -/
theorem sixOrMore_singleLine_genericallyFinite (M : NormalForms k 4 f) (six : 6≤f) (line : singleLine M.base) :
    M.genericallyFinite := by
  let j : Fin 6 ↪ Fin f := Fin.castLEEmb six
  let N : NormalForms k 4 6 := ⟨M.outputs ∘ j,fun i ↦ M.quadratic (j i),M.independent.comp j j.injective,M.residual,M.cubic⟩
  have read (x) : N.mapValue x=M.mapValue x ∘ j := rfl
  have gen : N.genericallyFinite := by
    by_contra small
    obtain ⟨U,two,eq⟩ := normalForms_singleLine_zeroFiber M line
    obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.one_le_finrank_iff.mp (show 1≤finrank k U by omega))
    have van (x) (hx : x∈U) : N.mapValue x=0 := by
      have h : M.mapValue x=0 := (Set.ext_iff.mp eq x).mpr hx
      rw [read,h];rfl
    have sub : U≤Submodule.span k {v} := by
      intro w hw
      obtain ⟨c,rfl⟩ := sixQuaternary_smallImage_baseLine N small nv (van _ hv) (van _ hw)
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton v))
    have cap := Submodule.finrank_mono sub
    rw [two,finrank_span_singleton nv] at cap
    omega
  obtain ⟨g,⟨x,nz⟩,finite⟩ := gen
  refine ⟨rename j g,⟨x,by simpa only [eval_rename,←read] using nz⟩,fun y hy ↦ ?_⟩
  apply (finite (y ∘ j) (by simpa only [eval_rename] using hy)).subset
  intro z hz
  change N.mapValue z=y ∘ j
  rw [read,show M.mapValue z=y from hz]

/-- The nongenerically finite alternative for four independent quadratic
outputs has projective image a surface. -/
theorem fourOutput_smallImage_surface [IsAlgClosed k] (M : NormalForms k 4 4) (small : ¬M.genericallyFinite) :
    affineDim (Set.range M.mapValue)=3 := by
  obtain ⟨P,np,low⟩ := fourQuadrics_genericJacobian M.outputs M.quadratic M.independent (by decide)
  obtain ⟨x,hx⟩ : ∃ x : Vec k 4,eval x P≠0 := by
    by_contra! h
    exact np (MvPolynomial.funext fun x ↦ (h x).trans (map_zero _).symm)
  exact polynomialImage_dimension_of_jacobian M.outputs (fun y ↦ Nat.le_of_lt_succ
    (lt_of_not_ge fun large ↦ small (normalForms_genericallyFinite_of_rank M ⟨y,large⟩))) ⟨x,low x hx⟩

/-- Relative to `Claim.lineAndIsolatedPoints` and `Claim.fiveOutputsOneLine`, all that remains of
`Claim.singleLineSurfaceImage` is precisely its sharp four-output surface estimate, in the
original coordinates. -/
theorem singleLineSurfaceImage_iff_fourSharp (finite : Claim.lineAndIsolatedPoints) (five : Claim.fiveOutputsOneLine) :
    Claim.singleLineSurfaceImage ↔ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4
        (fun M ↦ singleLine M.base ∧ affineDim (Set.range M.mapValue)=3)) := by
  refine ⟨fun h K _ _ n ↦ (h K n).2,?_⟩
  intro sharpFour K _ _ n
  have low := basesThroughFive_of_strongCutoff strongCoefficientCutoff_proved K n
  refine ⟨(low.union ((finite K n).union ((five K n).union (sharpFour K n).withEpsilon))).monoFamily ?_,sharpFour K n⟩
  rintro F _ _ ⟨cod,f,M,pres,line⟩
  by_cases gen : M.genericallyFinite
  · exact Or.inr (Or.inl ⟨cod,f,M,pres,Or.inr ⟨line,gen⟩⟩)
  have cap : f<6 := lt_of_not_ge (fun six ↦ gen (sixOrMore_singleLine_genericallyFinite M six line))
  rcases (show f≤3 ∨ f=4 ∨ f=5 by omega) with small|rfl|rfl
  · left
    have bound : effective (geometric F)≤f+4 := by simpa only [finrank_prod,finrank_fin_fun] using effective_le_presentation pres
    rw [geometric,effective_baseChange] at bound
    omega
  · exact Or.inr (Or.inr (Or.inr ⟨cod,M,pres,line,fourOutput_smallImage_surface M gen⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨cod,M,pres,line⟩))

end DimensionGrowth
