/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSimpleAxisSystem
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputAxisSpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantFrameTests

/-! A single simultaneous projection preserves the rank-one point and
a direction in the base plane where its residual derivative is nonzero. -/
public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem sixOutput_simpleAxis_systemTests :
    NormalSystemTests 4 6 (fun _ _ ↦ sixOutputSimpleAxisSystem) := by
  intro R _ Q G
  obtain ⟨B,base⟩ := singleLine_finiteOutputTests 6 R Q
  let J : Matrix (Fin 6) (Fin 4) (Poly R 4) := Matrix.of fun i j ↦ pderiv j (Q i)
  obtain ⟨V,rank⟩ := determinantFrame_rankTests J 1
  let left := rename (R:=R) (Fin.castAdd 4 : Fin 4 → Fin (4+4))
  let right := rename (R:=R) (Fin.natAdd 4 : Fin 4 → Fin (4+4))
  let Qs := Finset.univ.image Q
  let A := ((V ∪ Qs) ∪ Finset.univ.image (X : Fin 4 → Poly R 4))
  let T : Poly R (4+4) := ∑ j : Fin 4, X (j.natAdd 4)*left (pderiv j G)
  let S := insert T (((insert G A).image left) ∪ Qs.image right)
  obtain ⟨C,points⟩ := polynomialFrame_specialization S
  refine ⟨B ∪ C,?_⟩
  rintro k l _ _ _ _ φ ψ same M N old new oldG newG ⟨line,gen,small,p,np,on,one,zero,w,bw,deriv⟩
  obtain ⟨line',gen',small'⟩ := base k l φ ψ
    (fun a ha ↦ same a (Finset.mem_union_left _ ha)) M N old new ⟨line,gen,small⟩
  obtain ⟨s,tests⟩ := points k l φ ψ (fun a ha ↦ same a (Finset.mem_union_right _ ha)) (Fin.append p w)
  let q : Vec l 4 := front s
  let v : Vec l 4 := back s
  have testAt (P) (hp : P ∈ insert G A) : eval₂ φ p P = 0 ↔ eval₂ ψ q P = 0 := by
    have h := tests (left P) (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem left hp)))
    rw [show left P=rename (Fin.castAdd 4) P from rfl,eval₂_rename,eval₂_rename,
      show Fin.append p w ∘ Fin.castAdd 4 = p from funext (Fin.append_left p w)] at h
    exact h
  have testDir (i) : eval₂ φ w (Q i) = 0 ↔ eval₂ ψ v (Q i) = 0 := by
    have h := tests (right (Q i)) (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem right (Finset.mem_image_of_mem Q (Finset.mem_univ i)))))
    rw [show right (Q i)=rename (Fin.natAdd 4) (Q i) from rfl,eval₂_rename,eval₂_rename,
      show Fin.append p w ∘ Fin.natAdd 4 = w from funext (Fin.append_right p w)] at h
    exact h
  have val {E : Type} [Field E] (ρ : R →+* E) (z : Vec E 4) (P : Poly R 4) :
      eval₂ ρ z P = eval z (map ρ P) := (eval_map ..).symm
  have eqJ {E : Type} [Field E] (ρ : R →+* E) (z : Vec E 4) (O : NormalForms E 4 6)
      (eq : ∀ i, map ρ (Q i) = O.outputs i) : J.map (eval₂Hom ρ z) = jacobian O.outputs z := by
    ext i j
    change eval₂ ρ z (pderiv j (Q i)) = eval z (pderiv j (O.outputs i))
    rw [val,←pderiv_map,eq]
  have rk := rank k l (eval₂Hom φ p) (eval₂Hom ψ q)
    (fun a ha ↦ testAt a (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ ha))))
  rw [eqJ φ p M old,eqJ ψ q N new] at rk
  refine ⟨line',gen',small',q,?_,?_,rk.mp one,?_,v,?_,?_⟩
  · intro z
    apply np
    funext i
    have h := testAt (X i) (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem X (Finset.mem_univ i))))
    simp only [eval₂_X] at h
    exact h.mpr (congrFun z i)
  · funext i
    have h := testAt (Q i) (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem Q (Finset.mem_univ i)))))
    rw [val,old,val,new] at h
    exact h.mp (congrFun on i)
  · have h := testAt G (Finset.mem_insert_self ..)
    rw [val,oldG,val,newG] at h
    exact h.mp zero
  · funext i
    have h := testDir i
    rw [val,old,val,new] at h
    exact h.mp (congrFun bw i)
  · have readT {E : Type} [Field E] (ρ : R →+* E) (z : Vec E (4+4)) :
        eval₂ ρ z T = back (m:=4) z ⬝ᵥ gradientAt (map ρ G) (front (n:=4) z) := by
      change eval₂Hom ρ z (∑ j : Fin 4, X (j.natAdd 4)*left (pderiv j G)) = _
      simp only [map_sum,map_mul,eval₂Hom_X',left,eval₂Hom_rename,coe_eval₂Hom,val,←pderiv_map]
      rfl
    have h := not_congr (tests T (Finset.mem_insert_self ..))
    rw [readT,readT,oldG,newG,show front (Fin.append p w)=p from funext (Fin.append_left p w),
      show back (Fin.append p w)=w from funext (Fin.append_right p w)] at h
    exact h.mp deriv

end DimensionGrowth
