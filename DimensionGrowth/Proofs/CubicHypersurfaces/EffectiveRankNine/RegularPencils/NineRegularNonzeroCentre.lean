/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularPairBandAssembly
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarReindex
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularResidueModel
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularProjectedTopRank
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularPairIncidence
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarProjection

/-! Fifth-scale rows for the actual nonopposite-scalar piece at nonzero
centre, with both open endpoints in the original nine coordinates. -/
public noncomputable section
open Matrix MvPolynomial Module Finset
open scoped Classical
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Sum the original ordered multiplier pairs in the regular centre of
the nine-variable fourth-moment argument over a residue field. The row table and constant are uniform
over the six-variable symmetric block and both coefficient polynomials. -/
theorem regularNonzeroCentre_rows (moment : Claim.twoOutputMoment := twoOutputMoment)
    (projection : Claim.projectScalarStrata := projectScalarStrata) : ∃ (p₀ b : ℕ) (C : ℝ),0≤C ∧
    ∀ (k : Type) [Field k] [Fintype k],
    p₀<ringChar k → ∀ (F : Poly k (6+3)),F.IsHomogeneous 3 → ∀ M : Mat k 6,M.IsSymm → M.det≠0 →
    ∀ (B : Fin 6 → Poly k 2) (c : Poly k 3), (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    2≤finrank k (Submodule.span k (Set.range B)) →
    (∀ x t,eval (Fin.append x t) F=t 0*quad M x+2*dot (fun i ↦ eval ![t 1,t 2] (B i)) x+eval t c) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    let Y := fun x : Vec k (6+3) ↦ back (m:=6) x 0
    fitsFifth (n:=9) (fun z ↦ scalarPiece ψ F {x | Y x≠0}
      (fun h x a r ↦ a*r*(a+r)≠0 ∧ Y (x+(r/(a+r)) • h)≠0) (front z) (back z)) C b := by
  obtain ⟨p,A,pos,assemble⟩ := regularCentreRowsOfBandBounds
  obtain ⟨q,E,b,project⟩ := exceptionalBands_project moment projection
  let L := 18+4*(18+max b 19)+4
  let D := A*max 0 E
  have dp : 0≤D := mul_nonneg pos.le (le_max_left ..)
  refine ⟨3+p+q,56+L+L+L,A+D+D+D,by linarith,?_⟩
  intro k _ _ char F hom M sym det B c hb hc rank model ψ nt
  let η := algebraMap k (Alg k)
  have large : 3<ringChar k := by omega
  have size : 3≤Fintype.card k := large.le.trans (Nat.le_of_dvd Fintype.card_pos
    ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have nz (i : ℕ) (pos : 0 < i) (hi : i≤3) : (i:k)≠0 := fun van ↦
    (hi.trans_lt large).not_ge (Nat.le_of_dvd pos ((ringChar.spec k i).mp van))
  let _ : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let _ : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero η).mpr (NeZero.ne (2:k))⟩
  let _ : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero η).mpr (NeZero.ne (3:k))⟩
  obtain ⟨rank',model'⟩ := binaryBlock_geometricModel size hom M B c hb hc rank model
  exact assemble b E k (by omega) F hom M sym det B c hb hc model ψ nt
    (project k (by omega) M sym det B c hb hc rank ψ nt rank' (geometric F) (hom.map η) model')

end DimensionGrowth.NineRegular
