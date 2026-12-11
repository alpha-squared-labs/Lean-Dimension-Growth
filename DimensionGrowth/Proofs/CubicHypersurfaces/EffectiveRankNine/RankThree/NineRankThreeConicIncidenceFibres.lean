/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicTestPolynomials
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicFrequencySlice
import Mathlib.LinearAlgebra.Matrix.Dual

/-! The first flat equation cuts the three-dimensional tangent image.
The second determines one twist in the normal frequency. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricConicFlatData
variable {k K : Type} [Field k] [Field K]

theorem onTests_append (p : Vec K 6) (e₂ e₁ σ t : K) :
    onTests (Fin.append p ![e₂,e₁,σ,t]) ↔ p=0 ∧ e₂=0 ∧ e₁=0 ∧ σ≠0 ∧ t≠0 := by
  change ((∀ i : Fin 6,Fin.append p ![e₂,e₁,σ,t] (i.castAdd 4)=0) ∧ e₂=0 ∧ e₁=0 ∧ σ≠0 ∧ t≠0) ↔ _
  simp only [Fin.append_left,funext_iff,Pi.zero_apply]

theorem incidence_fibres [IsAlgClosed K] [NeZero (2:K)] (D : QuadricConicFlatData k) (ι : k →+* K)
    (R : Submodule K (Vec K 6)) (rk : finrank K R=3)
    (fixed : ∀ v : Vec K 6,(D.projection.map ι)*ᵥv=v → v∈R)
    (active : ∃ x∈R,(ι ∘ D.axisLift) ⬝ᵥ x≠0) (axis : ι ∘ D.axis≠0)
    {b : ℕ} (cx : complexity (D.incidence ι) b) (s : Vec K 2) (h : Vec K 9) (a : Vec K 1) :
    dimAtMost {w : Vec K 9 | Fin.append s (Fin.append (Fin.append h a) w)∈D.incidence ι} 4 := by
  let S := {w : Vec K 9 | Fin.append s (Fin.append (Fin.append h a) w)∈D.incidence ι}
  let σ := s 0+s 1
  let d := s 0*s 1
  let t := a 0 • ((D.slope.map ι)*ᵥh)
  let A := fun i ↦ eval₂ ι h (D.gradient i)
  let bT := d • front (n:=3) A+σ^2 • (fun i ↦ eval₂ ι t (D.outputs i))
  let T (v : Vec K 6) := σ • v+bT
  let W := D.mixedLift.map ι*ᵥt
  let L := dotProductEquiv K (Fin 3) (ι ∘ D.axis)
  let Z := dotProductEquiv K (Fin 6) (ι ∘ D.axisLift)
  let q := σ^2*(4*t 0*((ι ∘ D.quadratic) ⬝ᵥ t)-W ⬝ᵥ ((D.tangent.map ι)*ᵥW))
  let l := σ^2*eval₂ ι t D.linear+d*L (back (m:=6) (n:=3) A)
  have on (w : Vec K 9) (hw : w∈S) :
      (D.projection.map ι)*ᵥT (front (n:=3) w)=T (front (n:=3) w) ∧
      q-2*Z (T (front (n:=3) w))=0 ∧
      4*t 0*(l+σ*L (back (m:=6) (n:=3) w))-2*(W ⬝ᵥ T (front (n:=3) w))=0 ∧ σ≠0 ∧ t 0≠0 := by
    have mem := (D.incidence_pack ι s h a w).mp hw
    rw [tests,onTests_append,sub_eq_zero] at mem
    have head : front (n:=3) (σ • w+d • A)+σ^2 • (fun i ↦ eval₂ ι t (D.outputs i))=T (front (n:=3) w) := by
      change (σ • front (n:=3) w+d • front (n:=3) A)+_=σ • front (n:=3) w+(_+_)
      rw [add_assoc]
    have tail : back (m:=6) (n:=3) (σ • w+d • A)=σ • back (m:=6) (n:=3) w+d • back (m:=6) (n:=3) A := rfl
    change (D.projection.map ι)*ᵥ_= _ ∧ q-2*Z _=0 ∧ 4*t 0*(σ^2*eval₂ ι t D.linear+
      (back (m:=6) (n:=3) (σ • w+d • A)) ⬝ᵥ (ι ∘ D.axis))-2*(W ⬝ᵥ _)=0 ∧ σ≠0 ∧ t 0≠0 at mem
    rw [head,tail,dotProduct_comm _ (ι ∘ D.axis)] at mem
    change (D.projection.map ι)*ᵥ_= _ ∧ q-2*Z _=0 ∧ 4*t 0*(σ^2*eval₂ ι t D.linear+
      L (σ • back (m:=6) (n:=3) w+d • back (m:=6) (n:=3) A))-2*(W ⬝ᵥ _)=0 ∧ σ≠0 ∧ t 0≠0 at mem
    simpa only [map_add,map_smul,smul_eq_mul,l,add_assoc,add_left_comm,add_comm] using mem
  rcases S.eq_empty_or_nonempty with emp|⟨w,hw⟩
  · exact Or.inl emp
  obtain ⟨_,_,_,ns,nt⟩ := on w hw
  let g (v : Vec K 6) := (2*(W ⬝ᵥ T v)/(4*t 0)-l)/σ
  have two : (2:K)≠0 := NeZero.ne _
  have four : (4:K)≠0 := by rw [show (4:K)=2*2 by norm_num];exact mul_ne_zero two two
  apply nineRankThree_conicFrequencySlice R rk Z active L (fun hz ↦ axis ((dotProductEquiv K (Fin 3)).injective (hz.trans (map_zero _).symm)))
    σ ns bT (q/2) g S ((cx.fibre s).fibre (Fin.append h a))
  intro x hx
  obtain ⟨fproj,e₂,e₁,_,_⟩ := on x hx
  refine ⟨fixed _ fproj,(eq_div_iff two).mpr (by linear_combination -e₂),?_⟩
  apply (eq_div_iff ns).mpr
  apply (eq_sub_iff_add_eq).mpr
  apply (eq_div_iff (mul_ne_zero four nt)).mpr
  linear_combination e₁

end DimensionGrowth.QuadricConicFlatData
