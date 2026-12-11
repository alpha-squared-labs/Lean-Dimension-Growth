/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicDenseLevels
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourCriticalGrid

/-! Centring the physical phase translates the three active frequencies
by a scalar multiple of the displacement square. Every compatible
centred point of a full sweep therefore has the displacement slope. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open RegularRadical

theorem quadricConic_veroneseSlope {k : Type} [Field k] (x p : Vec k 2) (np : p≠0) (r : k)
    (eq : veronese x=r • veronese p) : ∃ a : k,x=a • p := by
  have e0 : x 0^2=r*p 0^2 := congrFun eq 0
  have e1 : x 0*x 1=r*(p 0*p 1) := congrFun eq 1
  have e2 : x 1^2=r*p 1^2 := congrFun eq 2
  have cross : x 0*p 1-x 1*p 0=0 := by
    apply sq_eq_zero_iff.mp
    linear_combination (p 1)^2*e0-2*(p 0*p 1)*e1+(p 0)^2*e2
  by_cases z : p 0=0
  · have n : p 1≠0 := fun zero ↦ np (by ext i;fin_cases i <;> assumption)
    have van : x 0=0 := (mul_eq_zero.mp (by simpa only [z,mul_zero,sub_zero] using cross)).resolve_right n
    refine ⟨x 1/p 1,?_⟩
    ext i;fin_cases i <;> simp [z,van,n]
  refine ⟨x 0/p 0,?_⟩
  ext i;fin_cases i
  · simp [z]
  · change x 1=x 0/p 0*p 1
    field_simp
    linear_combination -cross

theorem nineRankThree_conicCentredSlope {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k 9) (hom : F.IsHomogeneous 3) (M : Mat k 6) (sym : M.IsSymm)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (V : QuadricConicFrame M B)
    (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun p ↦ eval p c) x t)
    (h w : Vec k 9) (U σ : k) (ns : σ≠0) (t : Vec k 3)
    (sweep : V.freeSweep (front (n:=3) w) (back (m:=6) h)) (np : Fin.tail (V.coordinates (back (m:=6) h))≠0)
    (hit : front (n:=3) (w+U • gradientAt F h)+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range) :
    ∃ a : k,Fin.tail (V.coordinates t)=a • Fin.tail (V.coordinates (back (m:=6) h)) := by
  let p := back (m:=6) (n:=3) h
  let v := front (m:=6) (n:=3) w
  let f := front (m:=6) (n:=3) (w+U • gradientAt F h)
  let u := Fin.tail (V.coordinates p)
  obtain ⟨a,av⟩ := (quadricConic_fullLine_iff (V.frequency v) u np).mp sweep
  apply quadricConic_veroneseSlope _ _ np (-(a+U)/σ)
  funext i
  let e := V.axes i
  have kill (b : Vec k 6) : e.val ⬝ᵥ M*ᵥb=0 := by
    rw [sym.dotProduct_mulVec_comm (x:=e.val) (y:=b),show M*ᵥe.val=0 from e.property,dotProduct_zero]
  have raw := NineRankFour.tangentGradient hom M sym B bh c ch model h
  have grad : e.val ⬝ᵥ front (n:=3) (gradientAt F h)=veronese u i := by
    rw [raw,quadricZeroCentreShift,dotProduct_add,dotProduct_smul,kill,smul_zero,zero_add]
    exact (quadricRadicalOutput_eval M B e p).symm.trans (V.output p i)
  obtain ⟨b,eq⟩ := hit
  have comp : e.val ⬝ᵥ (f+σ • quadricZeroCentreOutputs B t)=0 := eq ▸ kill b
  have app : e.val ⬝ᵥ v=a*veronese u i := congrFun av i
  have read : f=v+U • front (n:=3) (gradientAt F h) := rfl
  rw [read,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,app,grad,
    ←quadricRadicalOutput_eval M B e t,V.output] at comp
  change veronese (Fin.tail (V.coordinates t)) i=(-(a+U)/σ)*veronese u i
  field_simp
  linear_combination comp

end DimensionGrowth
