/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightIncidence
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightModels

/-! Integer equations for a positive binary output on a specified hyperplane.
The frame of its singular span and the polar witness may both be geometric. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

abbrev PositiveFlagLength (n s : ℕ) := FlagFrameLength n s+(s+n)
abbrev PositiveFlagTest (n s : ℕ) := FlagTestIndex n s ⊕ (Fin n ⊕ Unit)

def positiveFlagTests {R : Type} [CommRing R] {n s : ℕ} (F : Poly R n) (a : Vec R n) (j : Fin n)
    (v : Vec R (PositiveFlagLength n s)) : PositiveFlagTest n s → R :=
  let z := front v
  let x : Vec R n := back (back v)
  Sum.elim (flagTestValue F z j) (Sum.elim (fun i ↦ a i-a j*flagNormalEntries z i) (fun _ ↦ a ⬝ᵥ x))

def positivePolarValue {R : Type} [CommRing R] {n : ℕ} (F : Poly R n) (d x : Vec R n) : R :=
  ∑ i, d i*eval x (pderiv i F)

def positiveFlagOpen {R : Type} [CommRing R] {n s : ℕ} (F : Poly R n) (a : Vec R n) (c : FlagRankChart n s)
    (v : Vec R (PositiveFlagLength n s)) : R :=
  let z := front v
  let u : Vec R s := front (back v)
  let x : Vec R n := back (back v)
  flagRankValue c z*a c.1*positivePolarValue F (flagBasisEntries z *ᵥ u) x

theorem positiveFlagTests_map {R L : Type} [CommRing R] [CommRing L] {n s : ℕ} (φ : R →+* L)
    (F : Poly R n) (a : Vec R n) (j : Fin n) (v : Vec R (PositiveFlagLength n s)) (t : PositiveFlagTest n s) :
    φ (positiveFlagTests F a j v t)=positiveFlagTests (MvPolynomial.map φ F) (φ ∘ a) j (φ ∘ v) t := by
  rcases t with t | (i|_)
  · exact flagTestValue_map φ F _ j t
  · simp [positiveFlagTests,flagNormalEntries,front,Function.comp_def]
  · exact φ.map_dotProduct a (back (back v) : Vec R n)

theorem positiveFlagOpen_map {R L : Type} [CommRing R] [CommRing L] {n s : ℕ} (φ : R →+* L)
    (F : Poly R n) (a : Vec R n) (c : FlagRankChart n s) (v : Vec R (PositiveFlagLength n s)) :
    φ (positiveFlagOpen F a c v)=positiveFlagOpen (MvPolynomial.map φ F) (φ ∘ a) c (φ ∘ v) := by
  let z : Vec R (FlagFrameLength n s) := front v
  let u : Vec R s := front (back v)
  let x : Vec R n := back (back v)
  change φ (flagRankValue c z*a c.1*positivePolarValue F (flagBasisEntries z *ᵥ u) x)=_
  rw [map_mul,map_mul,flagRankValue_map]
  congr 1
  change φ (∑ i, (flagBasisEntries z *ᵥ u) i*eval x (pderiv i F))=
    ∑ i, (flagBasisEntries (φ ∘ z) *ᵥ (φ ∘ u)) i*eval (φ ∘ x) (pderiv i (MvPolynomial.map φ F))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,MvPolynomial.map_eval,←pderiv_map,φ.map_mulVec]
  rfl

private theorem scaledNormal {k : Type} [Field k] {n : ℕ} (y a : Vec k n) (j : Fin n) (one : y j=1)
    (same : (dotProductEquiv k (Fin n) y).ker=(dotProductEquiv k (Fin n) a).ker) :
    ∀ i, a i=a j*y i := by
  intro i
  let x : Vec k n := Pi.single i 1-y i • Pi.single j 1
  have val (b : Vec k n) : (dotProductEquiv k (Fin n) b) x=b i-y i*b j := by
    simp [x,dotProduct_sub,dotProduct_smul]
  have onY : x∈(dotProductEquiv k (Fin n) y).ker := LinearMap.mem_ker.mpr (by rw [val,one,mul_one,sub_self])
  have onA := LinearMap.mem_ker.mp (same ▸ onY : x∈(dotProductEquiv k (Fin n) a).ker)
  simpa only [val,sub_eq_zero,mul_comm] using onA

private theorem positiveFlagChart_iff {k : Type} [Field k] {n s : ℕ} (F : Poly k n) (a : Vec k n)
    (c : FlagRankChart n s) (v : Vec k (PositiveFlagLength n s)) :
    (let z := front v
     let u : Vec k s := front (back v)
     let x : Vec k n := back (back v)
     flagFrameTests F (flagBasisEntries z) (flagQuadricEntries z) (flagNormalEntries z) c.1 ∧
       (∀ i, a i=a c.1*flagNormalEntries z i) ∧ a ⬝ᵥ x=0 ∧ flagRankValue c z≠0 ∧ a c.1≠0 ∧
       eval x (polar F (flagBasisEntries z *ᵥ u))≠0) ↔
      (∀ t, positiveFlagTests F a c.1 v t=0) ∧ positiveFlagOpen F a c v≠0 := by
  have pol (d x : Vec k n) : eval x (polar F d)=positivePolarValue F d x := eval_polar_eq_dot_gradient F d x
  constructor
  · rintro ⟨tests,scaled,inH,rank,pivot,nonzero⟩
    refine ⟨?_,mul_ne_zero (mul_ne_zero rank pivot) ((pol ..) ▸ nonzero)⟩
    rintro (t|i|_)
    · exact (flagTestValue_iff ..).mpr tests t
    · exact sub_eq_zero.mpr (scaled i)
    · exact inH
  · rintro ⟨tests,openTest⟩
    obtain ⟨both,witness⟩ := mul_ne_zero_iff.mp openTest
    obtain ⟨rank,pivot⟩ := mul_ne_zero_iff.mp both
    exact ⟨(flagTestValue_iff ..).mp (fun t ↦ tests (.inl t)),fun i ↦ sub_eq_zero.mp (tests (.inr (.inl i))),
      tests (.inr (.inr ())),rank,pivot,fun zero ↦ witness ((pol ..).symm.trans zero)⟩

/-- The coefficient and normal parameters stay fixed. Only the frame entries
and the two polar arguments are existential in the incidence. -/
theorem positiveBinaryFlag_iff_chart {k : Type} [Field k] [NeZero (2:k)] {n s : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (size : s+3=n) (a : Vec k n) (nz : a≠0) :
    positiveBinaryFlag F (dotProductEquiv k (Fin n) a).ker ↔
      ∃ (c : FlagRankChart n s) (v : Vec k (PositiveFlagLength n s)),
        (∀ t, positiveFlagTests F a c.1 v t=0) ∧ positiveFlagOpen F a c v≠0 := by
  constructor
  · rintro ⟨A,S,R,flag,dim,rk,d,hd,x,hx,nonzero⟩
    obtain ⟨j,y,M,Q,tests,full,gram,ker,span⟩ := flagFrame_of_normalFlag_withSpan hom flag
      (show finrank k S=s by omega)
    obtain ⟨p,q,minor⟩ := (flagFrame_rank_iff_minor M s).mp full.ge
    obtain ⟨l,r,minor'⟩ := (flagFrame_rank_iff_minor (Mᵀ*Q*M) 3).mp (gram ▸ rk)
    obtain ⟨u,df⟩ := (span.symm ▸ hd : d ∈ M.mulVecLin.range)
    let c : FlagRankChart n s := (j,(p,q),(l,r))
    let z := flagFrameTuple y M Q
    let v := Fin.append z (Fin.append u x)
    have fz : front v=z := funext fun i ↦ Fin.append_left .. 
    have bv : back v=Fin.append u x := funext fun i ↦ Fin.append_right ..
    have fu : front (back v)=u := bv ▸ funext fun i ↦ Fin.append_left ..
    have bx : back (back v)=x := bv ▸ funext fun i ↦ Fin.append_right ..
    have scaled := scaledNormal y a j tests.1 ker
    have pivot : a j≠0 := fun zero ↦ nz (funext fun i ↦ (scaled i).trans (by rw [zero,zero_mul]; rfl))
    obtain ⟨ys,ms,qs⟩ := flagFrameTuple_read y M Q
    refine ⟨c,v,(positiveFlagChart_iff F a c v).mp ?_⟩
    simp only [fz,fu,bx,flagRankValue,c,z,ys,ms,qs]
    exact ⟨tests,scaled,hx,mul_ne_zero minor minor',pivot,by rwa [show M *ᵥ u=d from df]⟩
  · rintro ⟨c,v,values⟩
    obtain ⟨tests,scaled,inH,minor,pivot,witness⟩ := (positiveFlagChart_iff F a c v).mpr values
    let z : Vec k (FlagFrameLength n s) := front v
    let y := flagNormalEntries z
    let M := flagBasisEntries z
    let Q := flagQuadricEntries z
    obtain ⟨first,second⟩ := mul_ne_zero_iff.mp minor
    have full := (flagFrame_rank_iff_minor M s).mpr ⟨_,_,first⟩
    have rank := (flagFrame_rank_iff_minor (Mᵀ*Q*M) 3).mpr ⟨_,_,second⟩
    obtain ⟨dim,flag⟩ := flagFrame_to_normalFlag F hom M Q y tests full
    have aeq : a=a c.1 • y := funext scaled
    have same : (dotProductEquiv k (Fin n) y).ker=(dotProductEquiv k (Fin n) a).ker := by
      ext b
      change y ⬝ᵥ b=0 ↔ a ⬝ᵥ b=0
      conv_rhs => rw [aeq,smul_dotProduct,smul_eq_mul]
      simp [pivot]
    let u : Vec k s := front (back v)
    exact ⟨restrictedMatrixRadical Q M.mulVecLin.range,M.mulVecLin.range,(Mᵀ*Q*M).rank,
      same ▸ flag,(congrArg (·+3) dim).trans size,rank,M.mulVecLin u,⟨u,rfl⟩,back (back v),inH,witness⟩

end DimensionGrowth
