/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputDoubleAxisSystem
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputAxisSpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantFrameTests

/-! A single simultaneous projection preserves the rank-one point and
its singular lift and the derivative in the marked direction on the base plane. -/
public noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

private theorem singularFreeTests {R : Type} [CommRing R] (Q : Fin 6 → Poly R 4) (G : Poly R 4) :
    ∃ A : Finset (Poly R 4),∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l) (p : Vec k 4) (q : Vec l 4),
      (∀ f∈A,eval₂ φ p f=0 ↔ eval₂ ψ q f=0) →
      (∃ a : Vec k 6,(jacobian (fun i ↦ map φ (Q i)) p)ᵀ *ᵥ a+gradientAt (map φ G) p=0) →
        ∃ a : Vec l 6,(jacobian (fun i ↦ map ψ (Q i)) q)ᵀ *ᵥ a+gradientAt (map ψ G) q=0 := by
  let T (j : Fin 4) : Poly (Poly R 4) 6 := (∑ i : Fin 6,C (pderiv j (Q i))*X i)+C (pderiv j G)
  obtain ⟨A,keep⟩ := polynomialFrame_specialization (Finset.univ.image T)
  refine ⟨A,fun k l _ _ _ _ φ ψ p q same old ↦ ?_⟩
  have read {E : Type} [Field E] (ρ : R →+* E) (x : Vec E 4) (y : Vec E 6) (j : Fin 4) :
      eval₂ (eval₂Hom ρ x) y (T j)=((jacobian (fun i ↦ map ρ (Q i)) x)ᵀ *ᵥ y+gradientAt (map ρ G) x) j := by
    change eval₂Hom (eval₂Hom ρ x) y ((∑ i : Fin 6,C (pderiv j (Q i))*X i)+C (pderiv j G))=_
    simp only [map_add,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X',coe_eval₂Hom,←eval_map,←pderiv_map]
    rfl
  obtain ⟨a,ha⟩ := old
  obtain ⟨b,hb⟩ := keep k l (eval₂Hom φ p) (eval₂Hom ψ q) same a
  refine ⟨b,funext fun j ↦ ?_⟩
  have h := hb (T j) (Finset.mem_image_of_mem T (Finset.mem_univ j))
  rw [read,read] at h
  exact h.mp (congrFun ha j)

theorem sixOutput_doubleAxis_systemTests :
    NormalSystemTests 4 6 (fun _ _ ↦ sixOutputDoubleAxisSystem) := by
  intro R _ Q G
  obtain ⟨B,base⟩ := singleLine_finiteOutputTests 6 R Q
  let J : Matrix (Fin 6) (Fin 4) (Poly R 4) := Matrix.of fun i j ↦ pderiv j (Q i)
  obtain ⟨V,rank⟩ := determinantFrame_rankTests J 1
  let left := rename (R:=R) (Fin.castAdd 4 : Fin 4 → Fin (4+4))
  let right := rename (R:=R) (Fin.natAdd 4 : Fin 4 → Fin (4+4))
  let Qs := Finset.univ.image Q
  obtain ⟨D,lifts⟩ := singularFreeTests Q G
  let A := ((V ∪ Qs) ∪ Finset.univ.image (X : Fin 4 → Poly R 4))
  let F := (insert G A) ∪ D
  let T : Poly R (4+4) := ∑ j : Fin 4, X (j.castAdd 4)*right (pderiv j G)
  let S := insert T ((F.image left) ∪ Qs.image right)
  obtain ⟨C,points⟩ := polynomialFrame_specialization S
  refine ⟨B ∪ C,?_⟩
  rintro k l _ _ _ _ φ ψ same M N old new oldG newG ⟨line,gen,small,p,np,on,one,zero,alift,w,bw,deriv⟩
  obtain ⟨line',gen',small'⟩ := base k l φ ψ
    (fun a ha ↦ same a (Finset.mem_union_left _ ha)) M N old new ⟨line,gen,small⟩
  obtain ⟨s,tests⟩ := points k l φ ψ (fun a ha ↦ same a (Finset.mem_union_right _ ha)) (Fin.append p w)
  let q : Vec l 4 := front s
  let v : Vec l 4 := back s
  have first (P) (hp : P ∈ F) : eval₂ φ p P = 0 ↔ eval₂ ψ q P = 0 := by
    have h := tests (left P) (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem left hp)))
    rw [show left P=rename (Fin.castAdd 4) P from rfl,eval₂_rename,eval₂_rename,
      show Fin.append p w ∘ Fin.castAdd 4 = p from funext (Fin.append_left p w)] at h
    exact h
  have testAt (P) (hp : P ∈ insert G A) := first P (Finset.mem_union_left _ hp)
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
  have oldLift : ∃ a : Vec k 6,(jacobian (fun i ↦ map φ (Q i)) p)ᵀ *ᵥ a+gradientAt (map φ G) p=0 := by
    simpa only [old,oldG] using alift
  have lift := lifts k l φ ψ p q (fun f hf ↦ first f (Finset.mem_union_right _ hf)) oldLift
  refine ⟨line',gen',small',q,?_,?_,rk.mp one,?_,by simpa only [new,newG] using lift,v,?_,?_⟩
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
        eval₂ ρ z T = front (n:=4) z ⬝ᵥ gradientAt (map ρ G) (back (m:=4) z) := by
      change eval₂Hom ρ z (∑ j : Fin 4, X (j.castAdd 4)*right (pderiv j G)) = _
      simp only [map_sum,map_mul,eval₂Hom_X',right,eval₂Hom_rename,coe_eval₂Hom,val,←pderiv_map]
      rfl
    have h := not_congr (tests T (Finset.mem_insert_self ..))
    rw [readT,readT,oldG,newG,show front (Fin.append p w)=p from funext (Fin.append_left p w),
      show back (Fin.append p w)=w from funext (Fin.append_right p w)] at h
    exact h.mp deriv

/-- A bounded-norm element of the original number field preserves the
marked system, the effective dimension and geometric integrality. -/
theorem sixOutput_doubleAxis_certificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2 ≤ T → F.IsHomogeneous 3 →
      (∀ i, integralWidth (F.coeff i : K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → geomNormal g 4 6 sixOutputDoubleAxisSystem →
      ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm : ℝ) ≤ T^D ∧
        ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l), ρ z ≠ 0 →
          geoForm 3 (map ρ F) ∧ effective (map ρ F) = effective g ∧
            geomNormal (map ρ F) 4 6 sixOutputDoubleAxisSystem := by
  obtain ⟨D,cert⟩ := normalPresentation_systemCertificate K n 4 6 _ sixOutput_doubleAxis_systemTests
  refine ⟨D,?_⟩
  rintro F T big hom width g geo ⟨M,model,marked⟩
  obtain ⟨z,nz,size,keep⟩ := cert F T big hom width geo M model
  refine ⟨z,nz,size,?_⟩
  intro l _ ρ good
  obtain ⟨integral,eff,N,present,_,transfer⟩ := keep l ρ good
  exact ⟨integral,eff,N,present,transfer marked⟩

end DimensionGrowth
