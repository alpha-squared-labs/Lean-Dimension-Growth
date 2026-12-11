/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicSparse

/-! At a nonzero binary displacement the pencil of compatible levels
lies on the square cone precisely for frequencies on its generator.
Every compatible centre then projects to the same binary line. -/
public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
open RegularRadical

theorem quadricConic_fullLine_iff {k : Type} [Field k] (w : Vec k 3) (p : Vec k 2) (np : p≠0) :
    disc w=0 ∧ QuadricConicFrame.mixed w p=0 ↔ ∃ a : k,w=a • veronese p := by
  constructor
  · rintro ⟨det,m⟩
    change w 0*w 2-w 1^2=0 at det
    change w 0*p 1^2+w 2*p 0^2-2*w 1*(p 0*p 1)=0 at m
    have c0 : w 0*p 1-w 1*p 0=0 := by
      apply sq_eq_zero_iff.mp
      linear_combination (w 0)*m-(p 0)^2*det
    have c1 : w 1*p 1-w 2*p 0=0 := by
      apply sq_eq_zero_iff.mp
      linear_combination (w 2)*m-(p 1)^2*det
    by_cases h : p 0=0
    · have n : p 1≠0 := fun z ↦ np (by ext i;fin_cases i <;> assumption)
      have z0 : w 0=0 := (mul_eq_zero.mp (by simpa only [h,mul_zero,sub_zero] using c0)).resolve_right n
      have z1 : w 1=0 := (mul_eq_zero.mp (by simpa only [h,mul_zero,sub_zero] using c1)).resolve_right n
      refine ⟨w 2/(p 1)^2,?_⟩
      ext i
      fin_cases i <;> simp [veronese,h,z0,z1,n]
    refine ⟨w 0/(p 0)^2,?_⟩
    ext i
    fin_cases i
    · simp [veronese,h]
    · change w 1=w 0/p 0^2*(p 0*p 1)
      field_simp
      linear_combination -c0
    · change w 2=w 0/p 0^2*p 1^2
      field_simp
      linear_combination -(p 0)*c1-(p 1)*c0
  · rintro ⟨a,rfl⟩
    constructor <;> simp [disc,QuadricConicFrame.mixed,veronese] <;> ring

theorem quadricConic_denseCentre {k : Type} [Field k] [NeZero (2:k)] {N : ℕ}
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (V : QuadricConicFrame M B) (d v : Vec k N) (p t : Vec k 3) (b r : k) (den : b+r≠0)
    (full : V.freeSweep v p) (nz : Fin.tail (V.coordinates p)≠0)
    (hit : quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range) :
    ∃ a : k,Fin.tail (V.coordinates t)=a • Fin.tail (V.coordinates p) := by
  let u := Fin.tail (V.coordinates p)
  let s := b+r
  let m := b*r/s
  let x := Fin.tail (V.coordinates (t+(r/s) • p))
  obtain ⟨a,own⟩ := (quadricConic_fullLine_iff (V.frequency v) u nz).mp full
  have eq (i : Fin 3) : s*veronese x i+(a+m)*veronese u i=0 := by
    have c := quadricRegularRadical_compatibility M sym B bh d v p t b r den hit (V.axes i)
    change (V.frequency v) i+s*eval (t+(r/s) • p) (quadricRadicalOutputMap M B (V.axes i))+
      m*eval p (quadricRadicalOutputMap M B (V.axes i))=0 at c
    rw [own,V.output,V.output] at c
    change a*veronese u i+s*veronese x i+m*veronese u i=0 at c
    linear_combination c
  have e0 := eq 0
  have e1 := eq 1
  have e2 := eq 2
  change s*(x 0)^2+(a+m)*(u 0)^2=0 at e0
  change s*(x 0*x 1)+(a+m)*(u 0*u 1)=0 at e1
  change s*(x 1)^2+(a+m)*(u 1)^2=0 at e2
  have cross : x 0*u 1-x 1*u 0=0 := by
    apply sq_eq_zero_iff.mp
    apply mul_left_cancel₀ den
    change s*(x 0*u 1-x 1*u 0)^2=s*0
    linear_combination (u 1)^2*e0-2*(u 0*u 1)*e1+(u 0)^2*e2
  obtain ⟨a,eqx⟩ : ∃ a : k,x=a • u := by
    by_cases zero : u 0=0
    · have n : u 1≠0 := fun h ↦ nz (by ext i;fin_cases i <;> assumption)
      have van : x 0=0 := (mul_eq_zero.mp (by simpa only [zero,mul_zero,sub_zero] using cross)).resolve_right n
      refine ⟨x 1/u 1,?_⟩
      ext i;fin_cases i <;> simp [zero,van,n]
    refine ⟨x 0/u 0,?_⟩
    ext i;fin_cases i
    · simp [zero]
    · change x 1=x 0/u 0*u 1
      field_simp
      linear_combination -cross
  refine ⟨a-r/s,?_⟩
  have read (i : Fin 2) : x i=Fin.tail (V.coordinates t) i+(r/s)*u i := by
    simp only [x,map_add,map_smul,Fin.tail,Pi.add_apply,Pi.smul_apply,smul_eq_mul,u]
  ext i
  have c := (read i).symm.trans (congrFun eqx i)
  change Fin.tail (V.coordinates t) i=(a-r/s)*u i
  change Fin.tail (V.coordinates t) i+(r/s)*u i=a*u i at c
  linear_combination c

end DimensionGrowth
