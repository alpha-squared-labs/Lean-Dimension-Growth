/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineFlagSquareProjection
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularPairBandAssembly

/-! The positive first normal coordinate in the rank-six square model of
the quadric-span count in effective rank nine, in the original two-endpoint finite-field scalar sum. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth.NineRegular

theorem regularSquareRows (moment : Claim.squareOutputMoment) (projection : Claim.projectScalarStrata) :
    ∃ (p₀ b : ℕ) (C : ℝ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k],
    p₀<ringChar k → ∀ (F : Poly k 9),F.IsHomogeneous 3 →
    ∀ (M : Mat k 6),M.IsSymm → M.det≠0 →
    ∀ (B : Fin 6 → Poly k 2) (c : Poly k 3),(∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    squareScalarShape B c →
    (∀ x t,eval (Fin.append x t) F=t 0*quad M x+2*dot (fun i ↦ eval ![t 1,t 2] (B i)) x+eval t c) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    let Y := fun z : Vec k 9 ↦ back (m:=6) (n:=3) z 0
    fitsFifth (n:=9) (fun z ↦ scalarPiece ψ F {x | Y x≠0}
      (fun h x a r ↦ a*r*(a+r)≠0 ∧ Y (x+(r/(a+r)) • h)≠0) (front z) (back z)) C b := by
  obtain ⟨p,A,pos,assemble⟩ := regularCentreRowsOfBandBounds
  obtain ⟨q,E,b,project⟩ := squareExceptionalBands moment projection
  let L := 18+4*(18+max b 19)+4
  let D := A*max 0 E
  have dp : 0≤D := mul_nonneg pos.le (le_max_left ..)
  refine ⟨3+p+q,56+L+L+L,A+D+D+D,by linarith,?_⟩
  intro k _ _ char F hom M sym det B c hb hc shape model ψ nt
  let η := algebraMap k (Alg k)
  have high : 2<ringChar k := by omega
  let _ : NeZero (2:k) := ⟨fun zero ↦ high.not_ge (Nat.le_of_dvd (by decide : 0<2) ((ringChar.spec k 2).mp zero))⟩
  have high₃ : 3<ringChar k := by omega
  let _ : NeZero (3:k) := ⟨fun zero ↦ high₃.not_ge (Nat.le_of_dvd (by decide : 0<3) ((ringChar.spec k 3).mp zero))⟩
  let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero η).mpr (NeZero.ne (2:k))⟩
  exact assemble b E k (by omega) F hom M sym det B c hb hc model ψ nt
    (project k (by omega) M sym det B c hb hc shape ψ nt (geometric F) (hom.map η))

end DimensionGrowth.NineRegular
