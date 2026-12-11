/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalOriginal
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSectionVertexEndpointMask

/-! The regular-centre original row for a single nonsingular binary
output on a geometric span. Only the section vertex and hyperplane
enter the ground integration. -/

public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

theorem quadricOneBinary_regular_originalRows {k : Type} [Field k] [Fintype k] [IsGalois k (Alg k)]
    [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)] {N n R : ℕ} (ambient : N+4=n)
    (budget : 20+3*min R N≤5*N) (size : 3<Fintype.card k) {F : Poly k n}
    (hom : F.IsHomogeneous 3) (full : effective F=n) {H : Submodule k (Vec k n)}
    {A E S : Submodule (Alg k) (Vec (Alg k) n)} (flag : normalFlag (geometric F) A S (baseSpace H) R)
    (width : finrank (Alg k) S+3=n) (one : oneBinaryOutput (geometric F) E S (baseSpace H)) :
    ∃ Y : Dual k (Vec k n),Y.ker=H ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 →
      fitsFifth (fun z : Vec k (n+n) ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | geomGrid (quadricEndpointOpen (geometric F) A (baseSpace H) R) x}
          (fun h x b r ↦ b*r*(b+r)≠0 ∧ b*Y x+r*Y (x+h)≠0) (front z) (back z)) 2 (n+n+1) := by
  obtain ⟨L,M,B,C,sym,small,_,_,vertex,hyper,form⟩ := quadricOneBinary_groundVertexFrame hom flag width one ambient
  let Y := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 4 ↦ k) 0).comp ((LinearMap.snd k _ _).comp L.toLinearMap)
  have y (x : Vec k n) : Y x=(L x).2 0 := rfl
  refine ⟨Y,Submodule.ext (fun x ↦ (hyper x).symm),?_⟩
  intro ψ nt
  have onto := QuadricFourNormal.normalOutput_surjective size hom full L M sym B C form
  have vertexEq : sectionVertexSpace (geometric F) (baseSpace H)=E := (oneBinaryOutput_sectionVertex_of_odd (hom.map _) one).1
  have sub : baseSpace (sectionVertexSpace F H)≤S := by rw [sectionVertex_baseChange_of_odd F hom H,vertexEq];exact one.1
  obtain ⟨O,mask⟩ := quadricFlag_groundEndpoint_normalMask hom full flag width (sectionVertexSpace F H) (fun _ hx ↦ hx.1) sub L vertex
  let β := (4:ℝ)+M.rank/2
  let row : ℝ×ℕ := (β,0)
  let all : Chart (Alg k) (n+n) := ⟨[],[]⟩
  refine ⟨[row],by simp,?_,fun _ ↦ Set.univ,?_,?_⟩
  · intro a ha
    obtain rfl : a=row := by simpa using ha
    have rk : M.rank≤N := le_trans (Matrix.rank_le_card_width M) (by simp)
    have num : 20+3*M.rank≤5*N := by have := le_min small rk;omega
    have real : (20:ℝ)+3*M.rank≤5*N := by exact_mod_cast num
    change 6*((4:ℝ)+M.rank/2)-(0:ℕ)≤5*(n:ℝ)-16
    rw [←ambient];norm_num;linarith only [real]
  · intro a ha
    obtain rfl : a=row := by simpa using ha
    exact ⟨⟨by omega,[all],by simp,by simp [all,Chart.bounded],by simp [all,Chart.carrier]⟩,Or.inr ⟨Nat.zero_le _,by simp [row,affineDim_univ]⟩⟩
  · intro z
    refine ⟨row,by simp,Set.mem_univ _,?_⟩
    dsimp only
    split_ifs with removed
    · rw [norm_zero];exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · rw [mask]
      have keep : (fun h x b r ↦ b*r*(b+r)≠0 ∧ b*Y x+r*Y (x+h)≠0)=
          (fun (h x : Vec k n) (b r : k) ↦ b*r*(b+r)≠0 ∧ QuadricFourNormal.coeff (L h).2 (L x).2 b r≠0) := by
        funext h x b r
        simp only [y,map_add,QuadricFourNormal.coeff]
        rfl
      rw [keep]
      exact QuadricFourNormal.original_average F L M sym B onto C form O ψ nt (fun e ↦ NeZero.ne (2:k) (@CharP.cast_eq_zero k _ 2 (ringChar.of_eq e))) _ _

end DimensionGrowth
