/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineMinorProjection
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineFiniteLevelDescent
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineDifferential

/-! On a single projective base line the transverse Jacobian detects
exactly when every nonzero output fibre is finite. -/
public noncomputable section
open Module Matrix
namespace DimensionGrowth
variable {k : Type} [Field k] {f : ℕ}

private theorem baseRank_disjoint (M : NormalForms k 4 f) [NeZero (2:k)]
    (e : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k f)
    (output : ∀ x, M.mapValue (e x) = A (baseLineQuadraticValue x))
    (base : ∀ x, A (baseLineQuadraticValue x) = 0 → x 0 = 0 ∧ x 1 = 0)
    (full : ∀ p ≠ 0, M.mapValue p = 0 → 2 ≤ (jacobian M.outputs p).rank)
    (D : Vec k 7) (kernel : A D = 0) (minors : ∀ i j, BaseLineSix.minor D i j = 0) : D = 0 := by
  obtain ⟨d₀,d₁,d₂,det⟩ := BaseLineSix.pureMixed_of_minors A D kernel base minors
  let mixed : Vec k 4 := ![D 3,D 4,D 5,D 6]
  obtain ⟨u,z,factor⟩ := segreOutputDet_factor (v:=mixed) (sub_eq_zero.mpr det)
  have tensor : D = baseLineTensor u z := by
    funext i
    fin_cases i
    · exact d₀
    · exact d₁
    · exact d₂
    · exact congrFun factor 0
    · exact congrFun factor 1
    · exact congrFun factor 2
    · exact congrFun factor 3
  by_cases nz : z=0
  · rw [tensor,nz]
    exact (baseLineMixedMap _).map_zero
  let p := baseLineCoordinates k z
  let J := (jacobian M.outputs (e p)).mulVecLin
  let T := (J.comp e.toLinearMap).comp (baseLineTransverse k)
  have read (t : Vec k 4) : J (e t) = A (baseLineTensor ![t 0,t 1] z) := by
    apply smul_right_injective _ (NeZero.ne (2:k))
    have chord := M.quadraticValue_chord (e p) (e t)
    rw [←map_add,←map_sub,output,output,←map_sub] at chord
    change (2:k) • ((jacobian M.outputs (e p)) *ᵥ e t) = (2:k) • A _
    rw [←chord,←A.map_smul]
    apply congrArg A
    funext i
    fin_cases i <;> simp [p,baseLineCoordinates,baseLineQuadraticValue,baseLineTensor,
      baseLineMixedMap,baseLineTransverse] <;> ring
  have transverse (v : Vec k 2) : T v = A (baseLineTensor v z) := by
    have eq : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
    exact (read (baseLineTransverse k v)).trans (congrArg (fun w ↦ A (baseLineTensor w z)) eq)
  have range : J.range ≤ T.range := by
    rintro _ ⟨w,rfl⟩
    obtain ⟨t,rfl⟩ := e.surjective w
    exact ⟨![t 0,t 1],(transverse _).trans (read t).symm⟩
  have np : e p ≠ 0 := by
    intro zero
    have hp := e.map_eq_zero_iff.mp zero
    apply nz
    funext i
    fin_cases i
    · exact congrFun hp 2
    · exact congrFun hp 3
  have on : M.mapValue (e p) = 0 := (output p).trans
    (((baseLineQuadraticValue_zero p).mpr ⟨rfl,rfl⟩) ▸ A.map_zero)
  have rank := full (e p) np on
  rw [←finrank_range_mulVecLin] at rank
  have two := rank.trans (Submodule.finrank_mono range)
  have dims := T.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at dims
  have inj : Function.Injective T := LinearMap.ker_eq_bot.mp
    (Submodule.finrank_eq_zero.mp (by omega))
  have zero : u = 0 := inj ((transverse u).trans ((tensor ▸ kernel).trans T.map_zero.symm))
  rw [tensor,zero]
  funext i
  fin_cases i <;> simp [baseLineTensor,baseLineTransverse,baseLineMixedMap]

/-- For any number of independent quadrics through one geometric base
line in characteristic different from two, finite nonzero fibres are equivalent
to full transverse rank at every nonzero point of the base. -/
theorem singleLine_finiteLevels_iff_baseRank [IsAlgClosed k]
    (M : NormalForms k 4 f) (line : singleLine M.base) (two : (2:k) ≠ 0) :
    (∀ y ≠ 0, (M.fiber y).Finite) ↔
      ∀ p ≠ 0, M.mapValue p = 0 → 2 ≤ (jacobian M.outputs p).rank := by
  refine ⟨singleLine_finiteLevels_baseRank M line two,?_⟩
  intro full y ny
  let : NeZero (2:k) := ⟨two⟩
  obtain ⟨e,A,_,_,output,base⟩ := BaseLineSix.singleLine_quotientFrame M line
  have finite := BaseLineSix.nonzeroLevel_finite_of_disjoint A
    (baseRank_disjoint M e A output base full) y ny
  apply (finite.image e).subset
  intro x hx
  obtain ⟨t,rfl⟩ := e.surjective x
  exact ⟨t,(output t).symm.trans hx,rfl⟩

/-- Under the small-fibre hypotheses of `Claim.singleLineSmallFibers`, failure of finiteness is
detected by a rank-one Jacobian at a nonzero point of the geometric base. -/
theorem singleLine_finite_or_rankOne [IsAlgClosed k] (M : NormalForms k 4 f)
    (line : singleLine M.base) (two : (2:k) ≠ 0) (gen : M.genericallyFinite)
    (small : ∀ y ≠ 0, affineDim (M.fiber y) ≤ 1) :
    (∀ y ≠ 0, (M.fiber y).Finite) ∨
      ∃ p ≠ 0, M.mapValue p = 0 ∧ (jacobian M.outputs p).rank = 1 := by
  by_cases full : ∀ p ≠ 0, M.mapValue p = 0 → 2 ≤ (jacobian M.outputs p).rank
  · exact Or.inl ((singleLine_finiteLevels_iff_baseRank M line two).mpr full)
  push Not at full
  obtain ⟨p,np,on,low⟩ := full
  refine Or.inr ⟨p,np,on,?_⟩
  let : NeZero (2:k) := ⟨two⟩
  obtain ⟨U,d,fibre⟩ := normalForms_singleLine_zeroFiber M line
  have base (p) : M.mapValue p = 0 ↔ p ∈ U := Set.ext_iff.mp fibre p
  obtain ⟨D,marked⟩ := quaternaryBaseFrame_marked M U d (fun x hx ↦ (base x).mpr hx)
  obtain ⟨_,_,strata⟩ := D.baseJacobian_strata gen (fun x z ↦ (base _).trans (marked x z)) small
  obtain ⟨⟨x,z⟩,rfl⟩ := D.source.surjective p
  obtain rfl : x = 0 := (marked x z).mp ((base _).mp on)
  have nz : z ≠ 0 := by rintro rfl; exact np D.source.map_zero
  exact le_antisymm (by omega) ((strata z).2.1 nz)

end DimensionGrowth
