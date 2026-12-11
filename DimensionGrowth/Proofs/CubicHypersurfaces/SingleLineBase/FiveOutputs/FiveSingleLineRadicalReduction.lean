/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineCubicModel
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! The geometric normal form obtained from a smaller image is itself a
single-line system. This gives a two-way reduction of `Claim.fiveOutputsOneLine` over the ground
number field, while allowing its coordinate presentation over the closure. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem fiveSingleLine_squareBase {k : Type} [Field k] (M : NormalForms k 4 5)
    (out : ∀ x, M.mapValue x = ternarySquareCentreMap (Fin.tail x)) : singleLine M.base := by
  let L : Vec k 4 →ₗ[k] Vec k 2 := LinearMap.funLeft k k ![1,2]
  have onto : Function.Surjective L := fun y ↦
    ⟨![0,y 0,y 1,0], funext fun i ↦ by fin_cases i <;> rfl⟩
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  refine ⟨L.ker,by omega,?_⟩
  ext p
  change M.mapValue p.rep = 0 ↔ L p.rep = 0
  rw [out]
  constructor
  · intro h
    have x : p.rep 1 ^ 2 = 0 := congrFun h 0
    have y : p.rep 2 ^ 2 = 0 := congrFun h 2
    have hx := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp x
    have hy := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp y
    exact funext fun i ↦ by fin_cases i <;> first | exact hx | exact hy
  · intro h
    have hx : p.rep 1 = 0 := congrFun h 0
    have hy : p.rep 2 = 0 := congrFun h 1
    funext i
    fin_cases i <;> simp [ternarySquareCentreMap,Fin.tail,hx,hy]

theorem fiveSingleLineRadicalModel_singleLine {K : Type} [Field K] [CharZero K] {n : ℕ}
    {F : Poly K n} (model : fiveSingleLineRadicalModel (geometric F)) :
    geomNormal F 4 5 (fun M ↦ singleLine M.base) := by
  obtain ⟨G,cubic,_,L,onto,values⟩ := model
  let M := fiveSingleLineNormal G cubic
  have out := fiveSingleLineNormal_value G cubic
  refine ⟨M,⟨L,onto,fun x ↦ ?_⟩,fiveSingleLine_squareBase M out⟩
  change eval x (geometric F) = dot (L x).1 (M.mapValue (L x).2) + eval (L x).2 G
  rw [out]
  exact values x

/-- Given `Claim.singleLineSmallFibers` and the plane-conic estimate, the exact remaining family
is the explicit radical-axis cubic in singular codimension three. -/
theorem fiveOutputsOneLine_iff_radicalModel_of_conics (small : Claim.singleLineSmallFibers)
    (conics : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),withEpsilon K n
      (fun F _ ↦ geomNormal F 4 5 (fun Q ↦ Q.vanishesOnPlaneConic 1))) :
    Claim.fiveOutputsOneLine ↔ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ fiveSingleLineRadicalModel (geometric F)) := by
  constructor
  · intro all K _ _ n
    exact (all K n).monoFamily fun _ _ _ h ↦ ⟨h.1,fiveSingleLineRadicalModel_singleLine h.2⟩
  intro rest
  apply (fiveOutputsOneLine_iff_smallImage_of_conics small conics).mpr
  intro K _ _ n
  apply (rest K n).monoFamily
  rintro F _ _ ⟨cod,M,model,line,smaller,_⟩
  exact ⟨cod,fiveSingleLine_radicalModel cod M model line smaller⟩

end DimensionGrowth
