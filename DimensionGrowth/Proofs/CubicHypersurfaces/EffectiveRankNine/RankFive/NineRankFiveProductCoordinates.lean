/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveProductLevel
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareNormalCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! Coordinates adapted to two marked linear factors of the radical
polar on the three-dimensional normal space. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem productNormalChange {k : Type} [Field k] (g : Vec k 3 →ₗ[k] k) (ng : g.comp flagTailLift≠0) :
    ∃ W : Vec k 3 ≃ₗ[k] Vec k 3,(∀ t,W t 0=t 0) ∧ ∀ t,g (W t)=t 1 := by
  obtain ⟨W,wy,wz⟩ := squareNormalChange (g.comp flagTailLift) ng
  let e : Vec k 3 := ![1,0,0]
  have read (t : Vec k 3) : g (W t)=t 1+t 0*g e := by
    have eq : flagTailLift (Fin.tail (W t))+t 0 • e=W t := by
      funext i;fin_cases i
      · simpa [e,flagTailLift] using (wy t).symm
      · simp [e,flagTailLift];rfl
      · simp [e,flagTailLift];rfl
    rw [←eq,map_add,map_smul,show g (flagTailLift (Fin.tail (W t)))=t 1 from wz t,smul_eq_mul]
  let f := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 3 ↦ k) 0).smulRight ((g e) • (Pi.single 1 (1:k) : Vec k 3))
  let T := (LinearMap.id : Vec k 3 →ₗ[k] Vec k 3)-f
  have head (v : Vec k 3) : T v 0=v 0 := by simp [T,f]
  have mid (v : Vec k 3) : T v 1=v 1-v 0*g e := by simp [T,f]
  have tail (v : Vec k 3) : T v 2=v 2 := by simp [T,f]
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).mpr (fun v h ↦ by
    have y : v 0=0 := (head v).symm.trans (congrFun h 0)
    have z : v 1=0 := by simpa [mid,y] using (congrFun h 1)
    have w : v 2=0 := (tail v).symm.trans (congrFun h 2)
    funext i;fin_cases i <;> assumption)
  let P := LinearEquiv.ofBijective T ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  exact ⟨P.trans W,fun t ↦ (wy (P t)).trans (head t),fun t ↦ (read (P t)).trans (by
    change T t 1+T t 0*g e=t 1
    rw [mid,head,sub_add_cancel])⟩

end DimensionGrowth
