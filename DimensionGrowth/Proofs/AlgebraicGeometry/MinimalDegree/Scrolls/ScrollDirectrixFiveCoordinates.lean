/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollRecognitionFromMinors
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Coordinates of the cubic scroll with positive blocks of degrees one
and two, allowing its full linear vertex. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.ScrollBlocks
variable {k : Type} [Field k] {n r : ℕ}

private theorem splitCoordinateMap {m : ℕ} (P : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective P) :
    ∃ (v : ℕ) (E : Vec k n ≃ₗ[k] (Vec k v × Vec k m)),∀ x,(E x).2=P x := by
  obtain ⟨R,right⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (x) : P (R x)=x := DFunLike.congr_fun right x
  let K := (LinearMap.id-R.comp P).codRestrict P.ker (fun x ↦ show P (x-R (P x))=0 by rw [map_sub,split,sub_self])
  let J := K.prod P
  have inj : Function.Injective J := by
    intro x y eq
    have q : P x=P y := congrArg Prod.snd eq
    have a : x-R (P x)=y-R (P y) := congrArg (fun v : P.ker × Vec k m ↦ (v.1 : Vec k n)) eq
    rw [q] at a
    simpa using congrArg (fun z ↦ z+R (P y)) a
  have sur : Function.Surjective J := by
    rintro ⟨x,y⟩
    refine ⟨x.val+R y,?_⟩
    have py : P (x.val+R y)=y := by rw [map_add,show P x.val=0 from x.property,zero_add,split]
    apply Prod.ext _ py
    apply Subtype.ext
    change x.val+R y-R (P (x.val+R y))=x.val
    rw [py,add_sub_cancel_right]
  let base := (Module.finBasis k P.ker).equivFun
  exact ⟨_,(LinearEquiv.ofBijective J ⟨inj,sur⟩).trans (base.prodCongr (LinearEquiv.refl k _)),fun x ↦ rfl⟩

theorem directrix_fiveCoordinates [IsAlgClosed k] (a : Fin r → ℕ)
    (L : Vec k n ≃ₗ[k] ((h : Fin r) → Fin (a h+1) → k)) (i j : Fin r)
    (one : a i=1) (two : a j=2) (others : ∀ h,h≠i → h≠j → a h=0) :
    ∃ (v : ℕ) (E : Vec k n ≃ₗ[k] (Vec k v × Vec k 5)),
      (∀ z A B C,E.symm (z,![A*B,A*C,B^2,B*C,C^2])∈scrollParameters a L) ∧
      (∀ y∈zeroLocus k (vanishingIdeal k (scrollParameters a L)),(E y).2 2≠0 →
        ∃ A B C,(E y).2=![A*B,A*C,B^2,B*C,C^2]) ∧
      ∀ y,L y j=0 → (E y).2 2=0 ∧ (E y).2 4=0 := by
  classical
  have ne : i≠j := fun e ↦ by have := e ▸ one;omega
  let sidx (b : Fin 2) : Fin (a i+1) := ⟨b.val,by have := b.isLt;omega⟩
  let lidx (b : Fin 3) : Fin (a j+1) := ⟨b.val,by have := b.isLt;omega⟩
  let row (h : Fin r) (b : Fin (a h+1)) : Module.Dual k (Vec k n) :=
    ((LinearMap.proj b).comp (LinearMap.proj h)).comp L.toLinearMap
  let P := LinearMap.pi ![row i (sidx 0),row i (sidx 1),row j (lidx 0),row j (lidx 1),row j (lidx 2)]
  have fs (y b) : P y ((b : Fin 2).castAdd 3)=L y i (sidx b) := by fin_cases b <;> rfl
  have fl (y b) : P y ((b : Fin 3).natAdd 2)=L y j (lidx b) := by fin_cases b <;> rfl
  have onto : Function.Surjective P := by
    intro v
    let x (h : Fin (a i+1)) := v ((h.cast (by omega : a i+1=2)).castAdd 3)
    let y (h : Fin (a j+1)) := v ((h.cast (by omega : a j+1=3)).natAdd 2)
    refine ⟨L.symm (Pi.single i x+Pi.single j y),?_⟩
    ext b
    fin_cases b <;> first
      | change L (L.symm _) i _=_; simp [sidx,ne,x]
      | change L (L.symm _) j _=_; simp [lidx,Ne.symm ne,y]
  obtain ⟨v,E,frame⟩ := splitCoordinateMap P onto
  refine ⟨v,E,?_,?_,?_⟩
  · intro z A B C
    let x := E.symm (z,![A*B,A*C,B^2,B*C,C^2])
    have coords : P x=![A*B,A*C,B^2,B*C,C^2] := by rw [←frame];simp [x]
    refine ⟨B,C,fun h ↦ if h=i then A else if h=j then 1 else L x h 0,?_⟩
    intro h b
    change L x h b=_
    by_cases short : h=i
    · subst h
      let b' : Fin 2 := ⟨b.val,by have := b.isLt;omega⟩
      have eq : sidx b'=b := rfl
      rw [←eq,←fs,coords]
      simp only [ite_true,one]
      change _=A*B^(1-b'.val)*C^b'.val
      generalize b'=w
      fin_cases w <;> simp
    by_cases long : h=j
    · subst h
      let b' : Fin 3 := ⟨b.val,by have := b.isLt;omega⟩
      have eq : lidx b'=b := rfl
      rw [←eq,←fl,coords]
      simp only [Ne.symm ne,ite_false,ite_true,two,one_mul]
      change _=B^(2-b'.val)*C^b'.val
      generalize b'=w
      fin_cases w <;> simp
    have zero := others h short long
    have bz : b=0 := Fin.ext (by have := b.isLt;omega)
    simp [short,long,zero,bz]
  · intro y hy nonzero
    obtain ⟨s,t,u,coords⟩ := parameters_of_minors a L y (fun i j ↦ hy _ (minorIdeal_le _ _ (minor_mem _ _ i j)))
    have non : u j≠0 := by
      intro killed
      apply nonzero
      change (E y).2 ((0:Fin 3).natAdd 2)=0
      rw [frame,fl,coords,killed,zero_mul,zero_mul]
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (u j) (by decide : 0<2)
    have bn : b≠0 := by rintro rfl;simp_all
    refine ⟨u i/b,b*s,b*t,?_⟩
    rw [frame]
    ext z
    fin_cases z <;> (first | change L y i _=_ | change L y j _=_) <;> rw [coords] <;>
      norm_num [one,two,sidx,lidx,←hb] <;> field_simp
  · intro y zero
    constructor
    · change (E y).2 ((0:Fin 3).natAdd 2)=0
      rw [frame,fl,zero];rfl
    · change (E y).2 ((2:Fin 3).natAdd 2)=0
      rw [frame,fl,zero];rfl

end DimensionGrowth.ScrollBlocks
