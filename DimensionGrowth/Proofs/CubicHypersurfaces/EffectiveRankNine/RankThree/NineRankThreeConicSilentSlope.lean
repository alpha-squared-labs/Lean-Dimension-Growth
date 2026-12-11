/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicBinaryTest
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! When the axial quadratic output vanishes, the flat second coefficient
depends only on the binary displacement. Failure of either compatibility
or this quadratic test supplies a single free radical combination. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open RegularRadical
variable {k : Type} [Field k] {M : Mat k 6} {B : Fin 6 → Poly k 3}

def QuadricConicFrame.mixedMap (V : QuadricConicFrame M B) : Vec k 3 →ₗ[k] Vec k 6 :=
  (Matrix.of fun i ↦ (quadricHessian k 3 (B i))*ᵥV.axis).mulVecLin

def QuadricConicFrame.flatSlope (V : QuadricConicFrame M B) (c : Poly k 3) (J : Vec k 6 →ₗ[k] Vec k 6) (r : Vec k 2) : Prop :=
  let t := V.binaryLift r
  let w := J (V.mixedMap t)
  M*ᵥw=V.mixedMap t ∧ 4*t 0*(gradientAt c V.axis ⬝ᵥ t)-quad M w=0

theorem quadricConic_nonflatTest (V : QuadricConicFrame M B) (c : Poly k 3) (J : Vec k 6 →ₗ[k] Vec k 6)
    (nonflat : ∃ r,¬V.flatSlope c J r) :
    ∃ d : Vec k 3,(∃ r,d ⬝ᵥ veronese r≠0) ∧ ∀ r,V.flatSlope c J r → d ⬝ᵥ veronese r=0 := by
  let E := V.binaryLift
  let Vb := V.mixedMap.comp E
  let W := J.comp Vb
  let A := M.mulVecLin.comp W-Vb
  let y := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 3 ↦ k) 0).comp E
  let g := (dotProductEquiv k (Fin 3) (gradientAt c V.axis)).comp E
  let form := 4 • ((LinearMap.mul k k).compl₁₂ y g)-(Matrix.toBilin' M).compl₁₂ W W
  have value (r : Vec k 2) : form r r=4*(E r 0)*(gradientAt c V.axis ⬝ᵥ E r)-quad M (W r) := by
    change (4:ℕ) • (E r 0*(gradientAt c V.axis ⬝ᵥ E r))-Matrix.toBilin' M (W r) (W r)=_
    rw [nsmul_eq_mul,Matrix.toBilin'_apply'];change _=_-((W r) ⬝ᵥ M*ᵥ(W r));push_cast;ring
  have iff (r) : V.flatSlope c J r ↔ A r=0 ∧ form r r=0 := by
    rw [value];exact and_congr_left fun _ ↦ sub_eq_zero.symm
  obtain ⟨r,bad⟩ := nonflat
  by_cases all : A r=0
  · obtain ⟨d,eq⟩ := quadricConic_binaryFormCoefficients form
    exact ⟨d,⟨r,fun zero ↦ bad ((iff r).mpr ⟨all,(eq r).trans zero⟩)⟩,fun s hs ↦ (eq s).symm.trans ((iff s).mp hs).2⟩
  obtain ⟨i,ni⟩ := Function.ne_iff.mp all
  let f := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 6 ↦ k) i).comp A
  obtain ⟨d,eq⟩ := quadricConic_binaryFormCoefficients ((LinearMap.mul k k).compl₁₂ f f)
  have read (s) : (A s i)*(A s i)=d ⬝ᵥ veronese s := eq s
  exact ⟨d,⟨r,(read r).symm.trans_ne (mul_ne_zero ni ni)⟩,fun s hs ↦ (read s).symm.trans (by rw [((iff s).mp hs).1];simp)⟩

theorem nineRankThree_conicSilentSlope [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    (large : 4<ringChar k) (F : Poly k 9) (hom : F.IsHomogeneous 3) (sym : M.IsSymm) (rk : M.rank=3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (V : QuadricConicFrame M B) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun p ↦ eval p c) x t)
    (marked : V.axis 0=0) (silent : quadricZeroCentreOutputs B V.axis=0)
    (J : Vec k 6 →ₗ[k] Vec k 6) (inv : ∀ b∈M.mulVecLin.range,M*ᵥJ b=b) (h w : Vec k 9) (s : Vec k 2)
    (sweep : V.freeSweep (front (n:=3) w) (back (m:=6) h)) (np : Fin.tail (V.coordinates (back (m:=6) h))≠0)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (high : 12*residueSize k^(5:ℝ)<‖quadricPhysicalPair F ψ h w s‖) :
    V.flatSlope c J (Fin.tail (V.coordinates (back (m:=6) h))) := by
  let σ := s 0+s 1
  let ρ := s 1/σ
  let f := w+(σ*ρ*(1-ρ)) • gradientAt F h
  let r := Fin.tail (V.coordinates (back (m:=6) (n:=3) h))
  let t := V.binaryLift r
  obtain ⟨ns,a,ny,tang,mixed,_,all⟩ := nineRankThree_conicLargePair large F hom M sym rk B bh V c ch model marked h w s sweep np ψ nt high
  change σ≠0 at ns
  have rep : V.coordinates.symm (Fin.cons 0 (a • r))=a • t := (V.binaryLift_apply _).symm.trans (V.binaryLift.map_smul a r)
  change V.coordinates.symm (Fin.cons 0 (a • r)) 0≠0 at ny
  rw [rep] at ny
  have na : a≠0 := left_ne_zero_of_mul ny
  let v := front (n:=3) f+σ • quadricZeroCentreOutputs B (a • t)
  let m := V.mixedMap t
  have mix (b : k) : quadricAxialMixed B (b • t) V.axis=b • m := V.mixedMap.map_smul b t
  rw [rep,mix,smul_smul] at mixed
  change (σ*a) • m∈M.mulVecLin.range at mixed
  have mem : m∈M.mulVecLin.range := by simpa only [smul_smul,inv_mul_cancel₀ (mul_ne_zero ns na),one_smul] using M.mulVecLin.range.smul_mem (σ*a)⁻¹ mixed
  have ok := inv _ mem
  rw [rep] at tang
  have tangent : M*ᵥJ v=v := inv v tang
  have hmix : M*ᵥ(σ • (a • J m))=σ • quadricAxialMixed B (a • t) V.axis := by rw [mix,mulVec_smul,mulVec_smul,ok]
  rw [rep] at all
  obtain ⟨lin,quad',_⟩ := all (J v) (σ • (a • J m)) (σ • (0 : Vec k 6)) tangent hmix (by rw [silent];simp)
  have h₂ := (quadricConic_clearedTests M sym c σ ns (back (m:=6) f) (a • t) V.axis ny (J v) (a • J m) 0 lin quad').1
  simp only [zero_dotProduct,mul_zero,sub_zero,mulVec_smul,dotProduct_smul,smul_dotProduct,Pi.smul_apply,smul_eq_mul] at h₂
  refine ⟨ok,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ns) (pow_ne_zero 2 na))
  change (σ^2*a^2)*(4*t 0*(gradientAt c V.axis ⬝ᵥ t)-(J m) ⬝ᵥ (M*ᵥJ m))=(σ^2*a^2)*0
  linear_combination h₂

end DimensionGrowth
