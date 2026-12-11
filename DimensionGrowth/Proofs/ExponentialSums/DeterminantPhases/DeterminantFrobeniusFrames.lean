/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.FiniteModels
import TauCeti.FieldTheory.IsAlgClosed.FrobeniusFixedPoints
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Invertible

/-! Lang's theorem supplies a change of matrix frame for the two
possible semilinear actions on a determinant model. Transposition
requires the square of the residue Frobenius. -/

public noncomputable section
open Matrix
namespace DimensionGrowth

variable {L : Type} [Field L] [IsAlgClosed L] {p f n : ℕ} [Fact p.Prime] [CharP L p]

private theorem determinantField_leftLang (hf : f≠0) (D : Mat L n) (unit : IsUnit D) :
    ∃ B : Mat L n, IsUnit B ∧ B.map (iterateFrobenius L p f)=D*B := by
  obtain ⟨B,b,eq⟩ := Matrix.exists_isUnit_mul_map_iterateFrobenius_eq (p:=p) hf (Matrix.isUnit_nonsing_inv_iff.mpr unit)
  refine ⟨B,b,?_⟩
  calc
    _ = (D*D⁻¹)*B.map (iterateFrobenius L p f) := by
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp unit),one_mul]
    _ = D*B := by rw [Matrix.mul_assoc,eq]

private theorem determinantField_rightLang (hf : f≠0) (D : Mat L n) (unit : IsUnit D) :
    ∃ S : Mat L n, IsUnit S ∧ S.map (iterateFrobenius L p f)=S*D := by
  obtain ⟨B,b,eq⟩ := determinantField_leftLang (p:=p) hf Dᵀ ((Matrix.isUnit_transpose _).mpr unit)
  refine ⟨Bᵀ,(Matrix.isUnit_transpose _).mpr b,?_⟩
  change (B.map (iterateFrobenius L p f))ᵀ=Bᵀ*D
  rw [eq,transpose_mul,transpose_transpose]

/-- In a split action the two Lang equations have exponent q.
In a transposed action a single Lang equation has exponent q². -/
theorem determinantField_frobeniusFrames (hf : f≠0) (twist : Bool) (U V : Mat L n)
    (hu : IsUnit U) (hv : IsUnit V) :
    let σ := iterateFrobenius L p f
    ∃ S T : Mat L n, IsUnit S ∧ IsUnit T ∧ ∀ M : Mat L n,
      S*(U*(if twist then (M.map σ)ᵀ else M.map σ)*V)*T=
        (if twist then ((S*M*T).map σ)ᵀ else (S*M*T).map σ) := by
  intro σ
  let F : Mat L n →+* Mat L n := σ.mapMatrix
  have mapt (M : Mat L n) : F Mᵀ=(F M)ᵀ := rfl
  cases twist with
  | false =>
    obtain ⟨S,hs,sz⟩ := determinantField_rightLang (p:=p) hf U hu
    obtain ⟨T,ht,tz⟩ := determinantField_leftLang (p:=p) hf V hv
    refine ⟨S,T,hs,ht,fun M ↦ ?_⟩
    change S*(U*F M*V)*T=F (S*M*T)
    rw [map_mul,map_mul,show F S=S*U from sz,show F T=V*T from tz]
    simp only [Matrix.mul_assoc]
  | true =>
    have huV : IsUnit ((F V)ᵀ) := (Matrix.isUnit_transpose _).mpr (hv.map F)
    obtain ⟨S,hs,ss⟩ := determinantField_rightLang (p:=p) (f:=f+f) (by omega) (U*(F V)ᵀ) (hu.mul huV)
    have square : F (F S)=S*(U*(F V)ᵀ) := by
      have eq : F (F S)=S.map (iterateFrobenius L p (f+f)) := Matrix.ext fun i j ↦ (iterateFrobenius_add_apply ..).symm
      exact eq.trans ss
    let T := V⁻¹*(F S)ᵀ
    have ht : IsUnit T := (Matrix.isUnit_nonsing_inv_iff.mpr hv).mul ((Matrix.isUnit_transpose _).mpr (hs.map F))
    have vt : V*T=(F S)ᵀ := by
      rw [show T=V⁻¹*(F S)ᵀ from rfl,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hv),one_mul]
    have su : (F T)ᵀ=S*U := by
      apply huV.mul_left_inj.mp
      calc
        _ = (F (V*T))ᵀ := (Matrix.transpose_mul (F V) (F T)).symm.trans (congrArg Matrix.transpose (F.map_mul V T).symm)
        _ = F (F S) := by rw [vt,mapt,transpose_transpose]
        _ = _ := square.trans (Matrix.mul_assoc ..).symm
    refine ⟨S,T,hs,ht,fun M ↦ ?_⟩
    change S*(U*(F M)ᵀ*V)*T=(F (S*M*T))ᵀ
    rw [map_mul,map_mul,transpose_mul,transpose_mul,su]
    simp only [Matrix.mul_assoc,vt]

theorem determinantField_residueFrames (k : Type) [Field k] [Fintype k] (twist : Bool)
    (U V : Mat (Alg k) n) (hu : IsUnit U) (hv : IsUnit V) :
    let q := Fintype.card k
    ∃ S T : Mat (Alg k) n, IsUnit S ∧ IsUnit T ∧ ∀ M : Mat (Alg k) n,
      S*(U*(if twist then (M.map (·^q))ᵀ else M.map (·^q))*V)*T=
        (if twist then ((S*M*T).map (·^q))ᵀ else (S*M*T).map (·^q)) := by
  intro q
  obtain ⟨d,prime,card⟩ := FiniteField.card k (ringChar k)
  let : Fact (ringChar k).Prime := ⟨prime⟩
  have eq : (fun x : Alg k ↦ x^q)=iterateFrobenius (Alg k) (ringChar k) d := by
    funext x
    change x^Fintype.card k=x^(ringChar k)^d.val
    rw [card]
  rw [eq]
  obtain ⟨S,T,hS,hT,all⟩ := determinantField_frobeniusFrames (p:=ringChar k) d.2.ne' twist U V hu hv
  exact ⟨S,T,hS,hT,fun M ↦ all M⟩

end DimensionGrowth
