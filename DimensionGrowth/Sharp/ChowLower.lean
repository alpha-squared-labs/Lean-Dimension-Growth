/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ChowRays
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type} {n a r : ℕ}
variable {F P : Poly k 4} {e : Fin (r+1) ≃ ConicTestGrid}
variable {A : Poly k (4+4)} {G H : Poly k 4} {x y : Vec k 4}
variable {u v : Vec k 4}

theorem gridOfSweep {I : Ideal (Poly k (r+1))} (pr : IsProjectiveIdeal I)
    (h : x ∈ sweep F P e I) :
    ∃ C : PlaneCurve k, x ∈ C.pts ∧ (∀ y ∈ C.pts, eval y F = 0) ∧
      C.grid e ∈ zeroLocus k I := by
  obtain ⟨_,hi,_,C,hx,on,c,nc,rfl⟩ := h
  exact ⟨C,hx,on,by simpa [smul_smul,nc] using projectiveScale pr hi c⁻¹⟩

theorem sliceLower {I : Ideal (Poly k (r+1))} {δ : ℕ} (pr : IsProjectiveIdeal I)
    (deg : DimDegree I 1 δ) (a : Vec k (r+1)) {b : Vec k (r+1)} (hb : b ∈ zeroLocus k I)
    (hit : a ⬝ᵥ b ≠ 0) {T : Finset k} (C : T → PlaneCurve k)
    (on : ∀ t, (C t).grid e ∈ zeroLocus k I) (van : ∀ t, a ⬝ᵥ (C t).grid e = 0)
    (inj : Function.Injective (fun t ↦ (C t).pts)) : T.card ≤ δ := by
  have miss : linForm a ∉ I := fun h ↦ hit ((evLin a b).symm.trans (hb _ h))
  have sectionDeg := section_dimDegree (d:=0) I pr deg (linHom a) miss (by decide)
  let U := rays (I ⊔ Ideal.span {linForm a})
  obtain ⟨fin,cap⟩ := linearComponents_count _ sectionDeg
  have bound : U.ncard ≤ δ := by simpa [U,rays] using cap
  let f (t : T) : U := ⟨_,cutRay pr (on t) ((C t).gridNZ e) (van t)⟩
  have one : Function.Injective f := fun i j h ↦
    inj ((C i).sameRay (C j) e (congrArg Subtype.val h))
  let _ : Fintype U := fin.fintype
  have le := Fintype.card_le_of_injective f one
  have hu : U.ncard = Fintype.card U := by rw [← Nat.card_eq_fintype_card]; rfl
  rw [Fintype.card_coe] at le
  exact le.trans (hu ▸ bound : Fintype.card U ≤ δ)

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpChowLower : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {r δ : ℕ}
    {e : Fin (r+1) ≃ ConicTestGrid} {j : Fin (r+1)} {F P : Poly k 4}
    {I : Ideal (Poly k (r+1))}, F.IsHomogeneous 4 → Irreducible F → conicWitness F ⊤ →
    IsProjectiveIdeal I → DimDegree I 1 δ → 2 ≤ affineDim (params F P e j ∩ zeroLocus k I) →
    4 ≤ δ

theorem Result.sharpChowLower : Claim.sharpChowLower := by
  intro k _ _ _ r δ e j F P I hom irr wit pr deg thick
  obtain ⟨G,good,openSet⟩ := Result.sharpChowSweep hom irr thick
  obtain ⟨z,hz,nz⟩ := good
  obtain ⟨D,_,_,hd⟩ := gridOfSweep pr (openSet z hz nz)
  obtain ⟨L,ne,val⟩ := D.linePolynomial e
  obtain ⟨A,_,⟨x,_,y,_,hx,hy,na⟩,avoid⟩ := wit
  obtain ⟨u,v,T,test,ind,num,root,pairs⟩ := Result.sharpFourRoots hom irr
    ⟨z,hz,nz⟩ (A:=A) ⟨x,y,hx,hy,na⟩ ne
  obtain ⟨a,h⟩ := lineFunctional e u v
  have check (C : PlaneCurve k) : a ⬝ᵥ C.grid e = eval (pluckerSix u v) C.form := h _ C.formHom
  have hit : a ⬝ᵥ D.grid e ≠ 0 := by rwa [check,← val]
  choose C inside contained on using fun t : T ↦ gridOfSweep pr
    (openSet _ (root t t.property).1 (root t t.property).2)
  rw [←num]
  refine sliceLower pr deg a hd hit C on ?_ ?_
  · intro t
    rw [check,(C t).value]
    exact (planeQuadric_line_incidence _ _ (C t).hom u v ind).mpr
      ⟨_,inside t,independentOnLine ind t⟩
  · intro s t eq
    by_contra n
    have mem : u+t.val • v ∈ (C s).pts := by
      change (C s).pts = (C t).pts at eq
      rw [eq]; exact inside t
    exact pairs _ s.property _ t.property (fun h ↦ n (Subtype.ext h))
      (avoid _ _ (root s s.property).1 ((C s).common (contained s) (inside s) mem))

end DimensionGrowth
