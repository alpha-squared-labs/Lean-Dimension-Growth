/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalOriginal
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarMoment

/-! Translation of the actual endpoint phase to its scalar barycentre
in an arbitrary ground normal frame. Both original endpoint exclusions
and the nonzero central coordinate are kept fibre by fibre. -/
public noncomputable section
open Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.QuadricFourNormal
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {n N : ℕ}

theorem original_centre (F : Poly k n) (hom : F.IsHomogeneous 3) (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4)
    (ψ : AddChar k ℂ) (h w : Vec k n) (b r : k) (den : b+r≠0) :
    let σ := b+r
    let ρ := r/σ
    let U := σ*ρ*(1-ρ)
    let f := w+U • gradientAt F h
    let p := (L h).2 0
    ‖phaseSum ψ {x | appendMask {y | (L y).2 0≠0} h x ∧ coeff (L h).2 (L x).2 b r≠0}
      (fun x ↦ b*eval x F+r*eval (x+h) F+dot w x)‖ =
    ‖∑ t : Vec k 4,if t 0≠0 ∧ (t 0+ -(ρ*p)≠0 ∧ t 0+(1-ρ)*p≠0) then
      ∑ x : Vec k N,ψ (σ*eval (L.symm (x,t)) F+dot (normalCovector L f) x+dot (tangentCovector L f) t) else 0‖ := by
  intro σ ρ U f p
  let off := U*(1-2*ρ)*eval h F-ρ*dot w h
  let Y : Dual k (Vec k n) := (LinearMap.proj 0).comp ((LinearMap.snd k _ _).comp L.toLinearMap)
  have left : (1-ρ)*σ=b := by dsimp [ρ,σ];field_simp [den];ring
  have right : ρ*σ=r := by dsimp [ρ,σ];field_simp [den]
  have plus (x : Vec k n) : x-ρ • h+h=x+(1-ρ) • h := by rw [sub_smul,one_smul];abel
  have test (x : Vec k n) : (appendMask {y | (L y).2 0≠0} h (x-ρ • h) ∧ coeff (L h).2 (L (x-ρ • h)).2 b r≠0) ↔
      Y x≠0 ∧ (Y x+ -(ρ*p)≠0 ∧ Y x+(1-ρ)*p≠0) := by
    change ((Y (x-ρ • h)≠0 ∧ Y (x-ρ • h+h)≠0) ∧ b*Y (x-ρ • h)+r*(Y (x-ρ • h)+Y h)≠0) ↔ _
    rw [plus,map_sub,map_add,map_smul,map_smul]
    change ((Y x-ρ*p≠0 ∧ Y x+(1-ρ)*p≠0) ∧ b*(Y x-ρ*p)+r*(Y x-ρ*p+p)≠0) ↔ _
    have eq : b*(Y x-ρ*p)+r*(Y x-ρ*p+p)=σ*Y x := by
      dsimp [ρ,σ];field_simp [den];ring
    rw [eq,mul_ne_zero_iff,and_iff_right den,sub_eq_add_neg]
    exact and_comm
  have phase (x : Vec k n) :
      b*eval (x-ρ • h) F+r*eval (x-ρ • h+h) F+dot w (x-ρ • h)=σ*eval x F+dot f x+off := by
    rw [plus]
    simpa only [left,right] using cubicRegularPair_centre hom x h w σ ρ
  let normalSum := ∑ t : Vec k 4,if t 0≠0 ∧ (t 0+ -(ρ*p)≠0 ∧ t 0+(1-ρ)*p≠0) then
      ∑ x : Vec k N,ψ (σ*eval (L.symm (x,t)) F+dot (normalCovector L f) x+dot (tangentCovector L f) t) else 0
  have raw : phaseSum ψ {x | appendMask {y | (L y).2 0≠0} h x ∧ coeff (L h).2 (L x).2 b r≠0}
      (fun x ↦ b*eval x F+r*eval (x+h) F+dot w x)=normalSum*ψ off := by
    unfold phaseSum
    rw [←Equiv.sum_comp (Equiv.subRight (ρ • h)),←L.symm.toEquiv.sum_comp,Fintype.sum_prod_type,sum_comm]
    simp only [normalSum,sum_mul,LinearEquiv.coe_toEquiv,Equiv.subRight_apply,Set.mem_ofPred_eq,test,phase]
    refine sum_congr rfl fun t _ ↦ ?_
    have head (x : Vec k N) : Y (L.symm (x,t))=t 0 := congrArg (fun s : Vec k N × Vec k 4 ↦ s.2 0) (L.apply_symm_apply (x,t))
    simp only [head,endpoint_dualFrame]
    split_ifs
    · simp only [sum_mul,←AddChar.map_add_eq_mul,add_assoc]
    · simp
  rw [raw,norm_mul,AddChar.norm_apply,mul_one]

end DimensionGrowth.QuadricFourNormal
