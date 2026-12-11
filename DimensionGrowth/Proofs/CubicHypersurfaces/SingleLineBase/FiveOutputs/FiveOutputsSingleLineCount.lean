/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternarySurfaceFibreConic
public import DimensionGrowth.Statements.Cubics
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldConeSingularLifts

/-! The nonzero surface fibres of five quaternary outputs are counted by
the plane-conic estimate. For `Claim.fiveOutputsOneLine` the residual case has no such fibre. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A common radical direction of the outputs cannot be singular for
the residual cubic in singular codimension three. Otherwise every point
above its normal line lies in the original singular cone. -/
theorem quaternaryRadical_residual_nonsingular {K : Type} [Field K] [CharZero K] {n f : ℕ}
    {F : Poly K n} (cod : singularCodim F 3) (M : NormalForms (Alg K) 4 f)
    (model : M.hasModel (geometric F)) (p : Vec (Alg K) 4) (np : p≠0)
    (base : M.mapValue p=0) (radical : jacobian M.outputs p=0) : p∉singularCone M.residual := by
  intro sp
  obtain ⟨L,onto,rep⟩ := model
  let k := Alg K
  let N := (LinearMap.snd k (Vec k f) (Vec k 4)).comp L
  have sur : Function.Surjective N := fun z ↦ (onto (0,z)).imp fun _ eq ↦ congrArg Prod.snd eq
  let S := (k ∙ p).comap N
  have sing : (S : Set _)⊆singularCone (geometric F) := by
    intro x hx
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (show N x∈k ∙ p from hx)
    have normal : (L x).2=a • p := ha.symm
    have vals : M.mapValue (L x).2=0 := funext fun i ↦ by
      change eval (L x).2 (M.outputs i)=0
      rw [normal,(M.quadratic i).eval_smul,show eval p (M.outputs i)=0 from congrFun base i,mul_zero]
    refine ⟨?_,?_⟩
    · calc
        eval x (geometric F) = dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual := rep x
        _ = 0 := by rw [vals,normal,M.cubic.eval_smul,sp.1]; simp [dot]
    have dead (P : Poly k 4) {d : ℕ} (hom : P.IsHomogeneous (d+1))
        (zero : ∀ j,eval p (pderiv j P)=0) (v : Vec k 4) : eval (a • p) (polar P v)=0 := by
      rw [eval_polar_eq_dot_gradient,show gradientAt P (a • p)=0 from funext fun j ↦ by
        change eval (a • p) (pderiv j P)=0
        rw [hom.pderiv.eval_smul,zero j,mul_zero]]
      simp [dot]
    intro j
    have h := normalModel_basePolar M L rep x (Pi.single j 1) vals
    rw [normal] at h
    have quad (i : Fin f) := dead (M.outputs i) (M.quadratic i)
      (fun l ↦ congrFun (congrFun radical i) l) (L (Pi.single j 1)).2
    simp only [quad,dead _ M.cubic sp.2 _,mul_zero,Finset.sum_const_zero,add_zero] at h
    simpa [polar,Pi.single_apply,ite_smul] using h
  obtain ⟨d,dim,eq⟩ := cod
  have le := (affineDim_mono sing).trans dim.le
  rw [subspace_affineDim] at le
  have bound : finrank k S≤d := by exact_mod_cast le
  have kr := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at kr
  change 4+finrank k N.ker=n at kr
  have width := quotientComap_finrank N sur (k ∙ p)
  rw [finrank_span_singleton np] at width
  change 1+finrank k N.ker=finrank k S at width
  omega

/-- This applies with an arbitrary geometric base and residual cubic. -/
theorem fiveOutputs_surfaceFibre_of_conics (K : Type) [Field K] [NumberField K] (n : ℕ)
    (conics : withEpsilon K n (fun F _ ↦ geomNormal F 4 5 (fun Q ↦ Q.vanishesOnPlaneConic 1))) :
    withEpsilon K n (fun F _ ↦ geomNormal F 4 5 (fun Q ↦
      ∃ y≠0,2≤affineDim (Q.fiber y))) := by
  apply conics.monoFamily
  rintro F _ _ ⟨M,model,y,ny,dim⟩
  exact ⟨M,model,quaternarySurfaceFibre_vanishesOnPlaneConic M y ny dim⟩

/-- Given the first estimate in `Claim.singleLineSmallFibers`, `Claim.fiveOutputsOneLine` reduces
to smaller-image systems whose every nonzero geometric level has dimension at most one. -/
theorem fiveOutputsOneLine_iff_smallImage_of_conics
    (small : Claim.singleLineSmallFibers)
    (conics : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),withEpsilon K n
      (fun F _ ↦ geomNormal F 4 5 (fun Q ↦ Q.vanishesOnPlaneConic 1))) :
    Claim.fiveOutputsOneLine ↔ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 5
        (fun Q ↦ singleLine Q.base ∧ ¬Q.genericallyFinite ∧ ∀ y≠0,affineDim (Q.fiber y)≤1)) := by
  constructor
  · intro all K _ _ n
    apply (all K n).monoFamily
    rintro F _ _ ⟨cod,M,model,line,_,_⟩
    exact ⟨cod,M,model,line⟩
  intro rest K _ _ n
  apply ((fiveOutputs_surfaceFibre_of_conics K n (conics K n)).union
    (((small K n).1).union (rest K n))).monoFamily
  rintro F _ _ ⟨cod,M,model,line⟩
  by_cases surface : ∃ y≠0,2≤affineDim (M.fiber y)
  · exact Or.inl ⟨M,model,surface⟩
  have low (y) (ny : y≠0) : affineDim (M.fiber y)≤1 :=
    ENat.WithBot.lt_add_one_iff.mp (lt_of_not_ge (fun h ↦ surface ⟨y,ny,h⟩))
  by_cases gen : M.genericallyFinite
  · exact Or.inr (Or.inl ⟨5,M,model,by decide,by decide,line,gen,low⟩)
  · exact Or.inr (Or.inr ⟨cod,M,model,line,gen,low⟩)

end DimensionGrowth
