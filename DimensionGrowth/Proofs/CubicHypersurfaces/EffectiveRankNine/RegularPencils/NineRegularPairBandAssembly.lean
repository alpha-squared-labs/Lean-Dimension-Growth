/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularBandSum
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarReindex
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularResidueModel
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularProjectedTopRank
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularPairIncidence
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarProjection

/-! The regular scalar sum for arbitrary nine-variable binary outputs,
given the finite-field bands with their actual displacement and frequency loci. -/
public noncomputable section
open Matrix MvPolynomial Module Finset
open scoped Classical
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Assemble any three proven scalar bands in the nine-variable regular
centre with the uniform signed pair amplitudes on the two selected endpoints. -/
theorem regularCentreRowsOfBandBounds :
    ∃ (p₀ : ℕ) (A : ℝ),0<A ∧ ∀ (b : ℕ) (E : ℝ) (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
    p₀<ringChar k → ∀ (F : Poly k 9), F.IsHomogeneous 3 →
    ∀ (M : Mat k 6),M.IsSymm → M.det≠0 → ∀ (B : Fin 6 → Poly k 2) (c : Poly k 3),
    (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=t 0*quad M x+2*dot (fun i ↦ eval ![t 1,t 2] (B i)) x+eval t c) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    (∀ i t : Fin 3,let S := pairIncidence (geometric F) (bandSupport M⁻¹ B c ψ i)
      let V := {z | (S z).Nonempty ∧ affineDim (S z)=t.val}
      complexity V b ∧ codimAtLeast V (bandCodimension i t) ∧
        ∀ z∈V,CardBound {s : Vec k 2 | geomGrid (S z) s} (E*residueSize k^t.val)) →
    let Y := fun x : Vec k 9 ↦ back (m:=6) (n:=3) x 0
    let L := 18+4*(18+max b 19)+4
    let D := A*max 0 E
    fitsFifth (n:=9) (fun z ↦ scalarPiece ψ F {x | Y x≠0}
      (fun h x a r ↦ a*r*(a+r)≠0 ∧ Y (x+(r/(a+r)) • h)≠0) (front z) (back z)) (A+D+D+D) (56+L+L+L) := by
  classical
  obtain ⟨p,A,pos,amp⟩ := commonPair_amplitudes
  refine ⟨p,A,pos,?_⟩
  intro b E k _ _ _ _ char F hom M sym det B c hb hc model ψ nt str Y L D
  let η := algebraMap k (Alg k)
  let S := fun i ↦ pairIncidence (geometric F) (bandSupport M⁻¹ B c ψ i)
  let P := fun (z : Vec k (9+9)) s ↦ pairParameter (geometric F) (extendVec η (front (n:=9) z))
    (extendVec η (back (m:=9) z)) (extendVec η s)
  let active (i : Fin 3) z s := P z s∈bandSupport M⁻¹ B c ψ i
  let cls (z s) : Option (Fin 3) := if scalarScale s=0 then none else
    if active 2 z s then some 2 else if active 1 z s then some 1 else if active 0 z s then some 0 else none
  let T (z : Vec k (9+9)) (s : Vec k 2) := if scalarScale s≠0 then
    nineRegularScalarPair ψ F (front z) (back z) (s 0) (s 1) else 0
  have support (z s i) (hit : cls z s=some i) : geomGrid (S i (extendVec η z)) s := by
    have ok : scalarScale s≠0 := fun h ↦ by simp [cls,h] at hit
    have point : active i z s := by
      by_cases h₂ : active 2 z s
      · simp only [cls,ite_eq_right ok,ite_eq_left h₂,Option.some.injEq] at hit
        exact hit ▸ h₂
      by_cases h₁ : active 1 z s
      · simp only [cls,ite_eq_right ok,ite_eq_right h₂,ite_eq_left h₁,Option.some.injEq] at hit
        exact hit ▸ h₁
      by_cases h₀ : active 0 z s
      · simp only [cls,ite_eq_right ok,ite_eq_right h₂,ite_eq_right h₁,ite_eq_left h₀,Option.some.injEq] at hit
        exact hit ▸ h₀
      · simp [cls,ok,h₂,h₁,h₀] at hit
    refine ⟨?_,point⟩
    change η (s 0)*η (s 1)*(1-η (s 1))≠0
    simpa only [scalarScale,map_mul,map_sub,map_one] using (map_ne_zero η).mpr ok
  have bounds (z s) : ‖T z s‖≤A*residueSize k^((cls z s).elim (5/2:ℝ) bandExponent) := by
    by_cases zero : scalarScale s=0
    · simpa [T,zero,residueSize] using mul_nonneg pos.le
        (Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card k)) ((cls z s).elim (5/2:ℝ) bandExponent))
    have ns : s 0≠0 := left_ne_zero_of_mul (left_ne_zero_of_mul zero)
    obtain ⟨six,five,four,ord⟩ := amp k (by omega) ψ F M B c nt hom sym det hb hc model (front z) (back z) s ns
    by_cases h₂ : active 2 z s
    · have classify : cls z s=some 2 := by simp [cls,zero,h₂]
      rw [classify,show (some (2:Fin 3)).elim (5/2:ℝ) bandExponent=4 by norm_num [bandExponent],Real.rpow_ofNat]
      simpa only [T,ite_eq_left zero] using six
    have cut : referenceEtale.rank (scalarFamily M⁻¹ B c) ψ (P z s) 6=0 := not_ne_iff.mp h₂
    by_cases h₁ : active 1 z s
    · have classify : cls z s=some 1 := by simp [cls,zero,h₂,h₁]
      rw [classify,show (some (1:Fin 3)).elim (5/2:ℝ) bandExponent=7/2 by norm_num [bandExponent]]
      simpa only [T,ite_eq_left zero] using five cut
    by_cases h₀ : active 0 z s
    · have classify : cls z s=some 0 := by simp [cls,zero,h₂,h₁,h₀]
      rw [classify,show (some (0:Fin 3)).elim (5/2:ℝ) bandExponent=3 by norm_num [bandExponent],Real.rpow_ofNat]
      simpa only [T,ite_eq_left zero] using four cut h₁
    · have classify : cls z s=none := by simp [cls,zero,h₂,h₁,h₀]
      rw [classify,Option.elim_none]
      simpa only [T,ite_eq_left zero] using ord h₀
  have table := fourBands_sumRows b A E pos.le S str T cls support bounds
  apply (congrArg (fun W : Vec k (9+9) → ℂ ↦ fitsFifth W (A+D+D+D) (56+L+L+L)) ?_).mpr table
  funext z
  exact regularPairSum ψ F (front z) (back z)

end DimensionGrowth.NineRegular
