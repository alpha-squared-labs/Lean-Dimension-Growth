/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicCentredSlope
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicHighLine
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicLargeCentre

/-! For a full sweep at nonzero binary displacement, a physical pair
above twelve fifth powers forces both flat tests at a scalar multiple
of the displacement, in the original barycentric frequency. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankThree_conicLargePair {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    (large : 4<ringChar k) (F : Poly k 9) (hom : F.IsHomogeneous 3) (M : Mat k 6) (sym : M.IsSymm) (rank : M.rank=3)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (V : QuadricConicFrame M B)
    (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun p ↦ eval p c) x t)
    (marked : V.axis 0=0) (h w : Vec k 9) (s : Vec k 2)
    (sweep : V.freeSweep (front (n:=3) w) (back (m:=6) h)) (np : Fin.tail (V.coordinates (back (m:=6) h))≠0)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (high : 12*residueSize k^(5:ℝ)<‖quadricPhysicalPair F ψ h w s‖) :
    let σ := s 0+s 1
    let ρ := s 1/σ
    let f := w+(σ*ρ*(1-ρ)) • gradientAt F h
    σ≠0 ∧ ∃ a : k,let t := V.coordinates.symm (Fin.cons 0 (a • Fin.tail (V.coordinates (back (m:=6) h))))
      t 0≠0 ∧ front (n:=3) f+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range ∧
      σ • quadricAxialMixed B t V.axis∈M.mulVecLin.range ∧ σ • quadricZeroCentreOutputs B V.axis∈M.mulVecLin.range ∧
      ∀ x j z : Vec k 6,M*ᵥx=front (n:=3) f+σ • quadricZeroCentreOutputs B t →
        M*ᵥj=σ • quadricAxialMixed B t V.axis → M*ᵥz=σ • quadricZeroCentreOutputs B V.axis →
        quadricAxialLinear M c σ (back (m:=6) f) t V.axis x j=0 ∧ quadricAxialQuadratic M c σ t V.axis x j z=0 ∧ quad M z=0 := by
  intro σ ρ f
  have live : s 0*s 1*(s 0+s 1)≠0 := by
    intro zero
    rw [quadricPhysicalPair,ite_eq_right (not_not_intro zero),norm_zero] at high
    exact high.not_ge (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  let v := front (m:=6) (n:=3) f
  let l := back (m:=6) (n:=3) f
  let p := back (m:=6) (n:=3) h
  have ns : σ≠0 := right_ne_zero_of_mul live
  have pair := quadricPhysicalPair_centre hom ψ h w s live
  dsimp only at pair
  rw [pair,norm_mul,AddChar.norm_apply,one_mul] at high
  let K := 3*residueSize k^(5:ℝ)
  have high' : 4*K<‖∑ t : Vec k 3,if t 0≠0 ∧ (t 0+ -(ρ*p 0)≠0 ∧ t 0+(1-ρ)*p 0≠0) then quadricCentredRay F ψ σ v l t else 0‖ := by
    rw [show 4*K=12*residueSize k^(5:ℝ) by dsimp only [K];ring]
    exact high
  obtain ⟨y,ny,big⟩ := quadricConic_largeCentreLine (by omega) F M sym B V c model marked σ ns v l (-(ρ*p 0)) ((1-ρ)*p 0) ψ nt K
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) high'
  let t := V.coordinates.symm (Fin.cons 0 y)
  have big' : 3*residueSize k^(((6:ℕ):ℝ)-M.rank/2+1/2)<‖∑ a : k,quadricCentredRay F ψ σ v l (t+a • V.axis)‖ := by
    rw [rank,show (((6:ℕ):ℝ)-((3:ℕ):ℝ)/2+1/2)=5 by norm_num]
    exact big
  obtain ⟨tangent,mixed,axis⟩ := quadricConic_highLine_ranges (by omega) F M sym B bh _ model σ ns v l t V.axis ny marked ψ nt big'
  obtain ⟨a,prop⟩ := nineRankThree_conicCentredSlope F hom M sym B bh V c ch model h w (σ*ρ*(1-ρ)) σ ns t sweep np tangent
  have yt : y=a • Fin.tail (V.coordinates p) := by simpa only [t,V.coordinates.apply_symm_apply,Fin.tail_cons] using prop
  refine ⟨ns,a,?_⟩
  rw [←yt]
  exact ⟨ny,tangent,mixed,axis,fun x j z hx hj hz ↦
    quadricConic_flatLine_tests large F M sym B bh c ch model σ ns v l t V.axis ny marked x j z hx hj hz ψ nt big'⟩

end DimensionGrowth
