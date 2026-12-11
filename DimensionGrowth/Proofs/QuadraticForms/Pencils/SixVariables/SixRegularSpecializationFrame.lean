/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricFrameTests
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import Mathlib.Algebra.MvPolynomial.Funext

/-! Coefficient-ring frames for regular binary pencil presentations.
All entries are coordinates over the original coefficient ring. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixRegular

variable {R S k : Type} [CommRing R] [CommRing S] [Field k] {n m : ℕ}

structure Frame (R : Type) [CommRing R] (n : ℕ) (m : ℕ := 6) where
  A : Matrix (Fin (m+2)) (Fin n) R
  entries : Fin 2 → Mat R m
  forms : Fin m → Poly R 2
  tail : Poly R 2

def Frame.change (U : Frame R n m) (φ : R →+* S) : Frame S n m :=
  ⟨U.A.map φ,fun i ↦ (U.entries i).map φ,fun i ↦ map φ (U.forms i),map φ U.tail⟩

def Frame.member (U : Frame R n m) (a : Fin 2) : Mat R m :=
  fun i j ↦ U.entries a (min i j) (max i j)

theorem Frame.symm (U : Frame R n m) (a : Fin 2) : (U.member a).IsSymm := by
  ext i j
  exact congrArg₂ (U.entries a) (min_comm j i) (max_comm j i)

def Frame.matrixAt (U : Frame R n m) (t : Vec R 2) : Mat R m := t 0 • U.member 0+t 1 • U.member 1

def Frame.pencil (U : Frame k n m) (hq : ∀ i,(U.forms i).IsHomogeneous 2) (hc : U.tail.IsHomogeneous 3) : Pencil k m :=
  ⟨U.member 0,U.member 1,U.symm 0,U.symm 1,U.forms,hq,U.tail,hc⟩

def Frame.equation (U : Frame R n m) : Poly R (m+2) :=
  let x (i : Fin m) := (X (i.castAdd 2) : Poly R (m+2))
  let t (j : Fin 2) := (X (j.natAdd m) : Poly R (m+2))
  let matrix (i j : Fin m) := t 0*C (U.member 0 i j)+t 1*C (U.member 1 i j)
  (∑ i,x i*∑ j,matrix i j*x j) + (∑ i,rename (Fin.natAdd m) (U.forms i)*x i)+rename (Fin.natAdd m) U.tail

def Frame.original (U : Frame R n m) : Poly R n := aeval (normalFrameEntry U.A) U.equation

theorem Frame.original_map (U : Frame R n m) (φ : R →+* S) : map φ U.original=(U.change φ).original := by
  have eq : map φ U.equation=(U.change φ).equation := by
    simp [Frame.equation,map_rename,Frame.change,Frame.member]
  have entries (i) : map φ (normalFrameEntry U.A i)=normalFrameEntry (U.change φ).A i := by simp [normalFrameEntry,Frame.change]
  simp only [Frame.original,map_aeval_eq_aeval_map_map,eq,entries]

theorem Frame.original_eval (U : Frame k n m) (x : Vec k n) : eval x U.original=eval (U.A *ᵥ x) U.equation := by
  change aeval (R:=k) x (aeval _ _)=_
  rw [comp_aeval_apply]
  have pt (i) : eval x (normalFrameEntry U.A i)=(U.A *ᵥ x) i := by simp [normalFrameEntry,mulVec,dotProduct]
  exact congrArg (fun v ↦ eval v U.equation) (funext pt)

theorem Frame.equation_eval (U : Frame k n m) (z : Vec k (m+2)) :
    let v := splitEndpointCoordinates k m 2 z
    eval z U.equation=quad (U.matrixAt v.2) v.1+dot (fun i ↦ eval v.2 (U.forms i)) v.1+eval v.2 U.tail := by
  change eval z U.equation=quad (U.matrixAt (back (m:=m) (n:=2) z)) (front (m:=m) (n:=2) z)+dot (fun i ↦ eval (back (m:=m) (n:=2) z) (U.forms i)) (front (m:=m) (n:=2) z)+eval (back (m:=m) (n:=2) z) U.tail
  simp [Frame.equation,Frame.matrixAt,front,back,eval_rename,quad,dot,mulVec,dotProduct]
  rfl

def geoModelAt (m : ℕ) (F : Poly k n) : Prop := ∃ P : Pencil k m,P.hasModel F ∧ P.minRank 3 ∧ P.regular

def Frame.valid (U : Frame k n m) : Prop := (∀ i,(U.forms i).IsHomogeneous 2) ∧ U.tail.IsHomogeneous 3 ∧
  Function.Surjective U.A.mulVec ∧ (∃ t,(U.matrixAt t).det≠0) ∧ (∀ t,t≠0 → 3≤(U.matrixAt t).rank)

theorem model_iff_at (m : ℕ) [Infinite k] (F : Poly k n) : geoModelAt m F ↔ ∃ U : Frame k n m,U.valid ∧ U.original=F := by
  let e := splitEndpointCoordinates k m 2
  constructor
  · rintro ⟨P,⟨D,onto,val⟩,low,reg⟩
    let L := e.symm.toLinearMap.comp D
    let U : Frame k n m := ⟨L.toMatrix',![P.M₀,P.M₁],P.b,P.C⟩
    have read (M : Mat k m) (sm : M.IsSymm) (i j) : M (min i j) (max i j)=M i j := by
      rcases le_total i j with h|h
      · rw [min_eq_left h,max_eq_right h]
      · rw [min_eq_right h,max_eq_left h]; exact sm.apply _ _
    have m₀ : U.member 0=P.M₀ := funext fun i ↦ funext fun j ↦ read _ P.sym₀ i j
    have m₁ : U.member 1=P.M₁ := funext fun i ↦ funext fun j ↦ read _ P.sym₁ i j
    have mat (t) : U.matrixAt t=P.matrix t := by rw [Frame.matrixAt,Pencil.matrix,m₀,m₁]
    have image (x) : U.A *ᵥ x=L x := L.toMatrix'_mulVec x
    have sur : Function.Surjective U.A.mulVec := fun u ↦ by
      obtain ⟨v,hv⟩ := (e.symm.surjective.comp onto) u
      exact ⟨v,(image v).trans hv⟩
    refine ⟨U,⟨P.bquad,P.cubic,sur,?_,fun t nz ↦ mat t ▸ low t nz⟩,?_⟩
    · obtain ⟨t,nt⟩ := reg; exact ⟨t,mat t ▸ nt⟩
    · apply MvPolynomial.funext
      intro x
      have pt : e (L x)=D x := e.apply_symm_apply _
      rw [U.original_eval,U.equation_eval,image]
      change quad (U.matrixAt (e (L x)).2) (e (L x)).1+dot (fun i ↦ eval (e (L x)).2 (P.b i)) (e (L x)).1+eval (e (L x)).2 P.C=_
      rw [pt,mat,val]
  · rintro ⟨U,⟨hq,hc,sur,reg,low⟩,rfl⟩
    exact ⟨U.pencil hq hc,⟨e.toLinearMap.comp U.A.mulVecLin,e.surjective.comp sur,
      fun x ↦ (U.original_eval x).trans (U.equation_eval _)⟩,low,reg⟩

def geoModel (F : Poly k n) : Prop := geoModelAt 6 F

theorem model_iff [Infinite k] (F : Poly k n) :
    geoModel F ↔ ∃ U : Frame k n, U.valid ∧ U.original=F :=
  model_iff_at 6 F

end DimensionGrowth.SixRegular
