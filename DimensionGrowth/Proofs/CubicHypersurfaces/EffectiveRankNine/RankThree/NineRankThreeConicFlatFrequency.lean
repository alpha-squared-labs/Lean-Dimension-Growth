/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicFlatFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicClearedTests

/-! Every large physical pair on a full, nonzero binary sweep lies
in the ground-field chart after inserting its actual centre slope. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricConicFlatData
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]

theorem ofFrame_high (large : 4<ringChar k) (F : Poly k 9) (hom : F.IsHomogeneous 3)
    (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=3) (B : Fin 6 → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (V : QuadricConicFrame M B) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun p ↦ eval p c) x t)
    (marked : V.axis 0=0) (J : Vec k 6 →ₗ[k] Vec k 6) (inv : ∀ v∈M.mulVecLin.range,M*ᵥJ v=v)
    (h w : Vec k 9) (s : Vec k 2) (sweep : V.freeSweep (front (n:=3) w) (back (m:=6) h))
    (np : Fin.tail (V.coordinates (back (m:=6) h))≠0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (high : 12*residueSize k^(5:ℝ)<‖quadricPhysicalPair F ψ h w s‖) :
    ∃ a : k,onTests ((ofFrame F V c J).tests (RingHom.id k) s h a w) := by
  let σ := s 0+s 1
  let ρ := s 1/σ
  let f := w+(σ*ρ*(1-ρ)) • gradientAt F h
  obtain ⟨ns,a,nty,tangent,mixed,axis,all⟩ := nineRankThree_conicLargePair large F hom M sym rk B bh V c ch model marked h w s sweep np ψ nt high
  let t := V.coordinates.symm (Fin.cons 0 (a • Fin.tail (V.coordinates (back (m:=6) (n:=3) h))))
  let u := V.axis
  let v := front (n:=3) f+σ • quadricZeroCentreOutputs B t
  let W := J (quadricAxialMixed B t u)
  let Z := J (quadricZeroCentreOutputs B u)
  have hx : M*ᵥJ v=v := inv v tangent
  have cancel (b : Vec k 6) (mem : σ • b∈M.mulVecLin.range) : M*ᵥ(σ • J b)=σ • b := by
    rw [←map_smul];exact inv _ mem
  obtain ⟨linear,quadratic,_⟩ := all (J v) (σ • W) (σ • Z) hx (cancel _ mixed) (cancel _ axis)
  have cleared := quadricConic_clearedTests M sym c σ ns (back (m:=6) f) t u nty (J v) W Z linear quadratic
  rw [hx] at cleared
  let D := ofFrame F V c J
  have slope : a • (D.slope.map (RingHom.id k)*ᵥh)=t := by
    change a • ((slopeMap V).toMatrix'*ᵥh)=_
    rw [LinearMap.toMatrix'_mulVec]
    change a • (V.coordinates.symm ((flagTailLift (k:=k)) (Fin.tail (V.coordinates (back (m:=6) (n:=3) h)))))=t
    rw [←map_smul,←map_smul]
    apply congrArg V.coordinates.symm
    exact funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  have scale : σ*(σ*ρ*(1-ρ))=s 0*s 1 := by
    dsimp only [ρ];field_simp [show σ≠0 from ns];dsimp only [σ];ring
  have freq : σ • w+(s 0*s 1) • (fun i ↦ eval₂ (RingHom.id k) h (D.gradient i))=σ • f := by
    rw [show σ • f=σ • w+(σ*(σ*ρ*(1-ρ))) • gradientAt F h by rw [show f=_ from rfl,smul_add,smul_smul],scale]
    rfl
  have head : front (n:=3) (σ • f)+σ^2 • (fun i ↦ eval₂ (RingHom.id k) t (D.outputs i))=σ • v := by
    change σ • front (n:=3) f+σ^2 • quadricZeroCentreOutputs B t=σ • (front (n:=3) f+σ • quadricZeroCentreOutputs B t)
    rw [smul_add,smul_smul,pow_two]
  have Wread : D.mixedLift.map (RingHom.id k)*ᵥt=W := by
    change (J.toMatrix'*(Matrix.of fun i ↦ (quadricHessian k 3 (B i))*ᵥu))*ᵥt=J (quadricAxialMixed B t u)
    rw [←mulVec_mulVec,LinearMap.toMatrix'_mulVec];rfl
  refine ⟨a,?_⟩
  change onTests (D.tests (RingHom.id k) s h a w)
  simp only [tests]
  rw [slope,freq,head,Wread,onTests_append,sub_eq_zero]
  refine ⟨?_,cleared.1,cleared.2,ns,nty⟩
  change (M*J.toMatrix')*ᵥ(σ • v)=σ • v
  rw [←mulVec_mulVec,LinearMap.toMatrix'_mulVec,map_smul,mulVec_smul,hx]

end DimensionGrowth.QuadricConicFlatData
