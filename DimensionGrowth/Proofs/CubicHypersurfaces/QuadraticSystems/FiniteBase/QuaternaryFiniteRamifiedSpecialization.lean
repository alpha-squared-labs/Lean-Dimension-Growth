/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteStableProjective
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantFrameTests

/-! Good reduction of the ramified-base obstruction tests the same point
and the same singular lift in the original system of output quadrics. -/

public noncomputable section
open Module MvPolynomial NumberField Matrix
open scoped Classical
namespace DimensionGrowth

/-- Excluding a nonzero base vector of Jacobian rank at most one with a
singular lift on the residual cubic is a finite coefficient test. -/
theorem quaternaryFinite_unramifiedSystemTests (f : ℕ) : NormalSystemTests 4 f
    (fun _ _ M ↦ M.base.Finite ∧ M.genericallyFinite ∧ ¬ramifiedResidualBase M) := by
  intro R _ Q G
  obtain ⟨B,shape⟩ := quaternaryFinite_genericOutputTests f R Q
  let lift := rename (R:=R) (Fin.castAdd f : Fin 4 → Fin (4+f))
  let J : Matrix (Fin f) (Fin 4) (Poly R (4+f)) := Matrix.of fun i j ↦ lift (pderiv j (Q i))
  let D (j : Fin 4) : Poly R (4+f) := (∑ i : Fin f,J i j * X (i.natAdd 4))+lift (pderiv j G)
  obtain ⟨U,rk₀⟩ := determinantFrame_rankTests J 0
  obtain ⟨V,rk₁⟩ := determinantFrame_rankTests J 1
  let S := ((U∪V)∪Finset.univ.image D)∪(insert (lift G)
    ((Finset.univ.image (fun i ↦ lift (Q i)))∪Finset.univ.image (fun i : Fin 4 ↦ lift (X i))))
  obtain ⟨A,points⟩ := polynomialFrame_specialization S
  refine ⟨A∪B,?_⟩
  rintro k l _ _ _ _ φ ψ same M N old new oldG newG ⟨base,gen,no⟩
  obtain ⟨finite,generic⟩ := shape k l φ ψ (fun a h ↦ same a (Finset.mem_union_right _ h)) M N old new ⟨base,gen⟩
  refine ⟨finite,generic,?_⟩
  rintro ⟨p,np,on,zero,low,a,crit⟩
  obtain ⟨z,keep⟩ := points l k ψ φ (fun c h ↦ (same c (Finset.mem_union_left _ h)).symm) (Fin.append p a)
  let q : Vec k 4 := front z
  let b : Vec k f := back z
  have value {E : Type} [Field E] (ρ : R →+* E) (s : Vec E (4+f)) (g : Poly R 4) :
      eval₂ ρ s (lift g)=eval (front (n:=f) s) (map ρ g) := by
    rw [show lift g=rename (Fin.castAdd f) g from rfl,eval₂_rename,eval_map]
    rfl
  have head : front (n:=f) (Fin.append p a)=p := funext (Fin.append_left p a)
  have tail : back (m:=4) (Fin.append p a)=a := funext (Fin.append_right p a)
  have compare (g : Poly R 4) (mem : lift g∈S) : eval p (map ψ g)=0 ↔ eval q (map φ g)=0 := by
    simpa only [value,head,q] using keep (lift g) mem
  have matrix {E : Type} [Field E] (ρ : R →+* E) (s : Vec E (4+f)) (O : NormalForms E 4 f)
      (out : ∀ i,map ρ (Q i)=O.outputs i) : J.map (eval₂Hom ρ s)=jacobian O.outputs (front s) := by
    ext i j
    change eval₂ ρ s (lift (pderiv j (Q i)))=eval (front s) (pderiv j (O.outputs i))
    rw [value,←pderiv_map,out]
  have rank0 := rk₀ l k (eval₂Hom ψ (Fin.append p a)) (eval₂Hom φ z)
    (fun g h ↦ keep g (by simp [S,h]))
  have rank1 := rk₁ l k (eval₂Hom ψ (Fin.append p a)) (eval₂Hom φ z)
    (fun g h ↦ keep g (by simp [S,h]))
  rw [matrix ψ _ N new,matrix φ _ M old,head] at rank0 rank1
  have der {E : Type} [Field E] (ρ : R →+* E) (s : Vec E (4+f)) (O : NormalForms E 4 f)
      (out : ∀ i,map ρ (Q i)=O.outputs i) (res : map ρ G=O.residual) (j : Fin 4) :
      eval₂ ρ s (D j)=((jacobian O.outputs (front s))ᵀ *ᵥ (back (m:=4) s)+gradientAt O.residual (front s)) j := by
    change eval₂Hom ρ s ((∑ i : Fin f,lift (pderiv j (Q i))*X (i.natAdd 4))+lift (pderiv j G))=_
    simp only [map_add,map_sum,map_mul,eval₂Hom_X',coe_eval₂Hom,value,←pderiv_map,out,res]
    rfl
  apply no
  refine ⟨q,?_,?_,?_,?_,b,?_⟩
  · intro van
    apply np
    funext i
    have hh := compare (X i) (by simp [S])
    simp only [map_X,eval_X] at hh
    exact hh.mpr (congrFun van i)
  · funext i
    have hh := compare (Q i) (by simp [S])
    rw [old,new] at hh
    exact hh.mp (congrFun on i)
  · have hh := compare G (by simp [S])
    rw [oldG,newG] at hh
    exact hh.mp zero
  · rcases (show (jacobian N.outputs p).rank=0 ∨ (jacobian N.outputs p).rank=1 by omega) with h|h
    · exact (rank0.mp h).trans_le (by decide)
    exact (rank1.mp h).le
  · funext j
    have hh := keep (D j) (by simp [S])
    rw [der ψ _ N new newG,der φ _ M old oldG,head,tail] at hh
    exact hh.mp (congrFun crit j)

/-- From six through ten outputs the unramified finite-base generic
family has the sharp count, with the original height and vertices. -/
theorem quaternaryFinite_unramified_sharp (good : Claim.goodReduction)
    (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (gauss : Claim.quadraticAndScalarSums) (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists)
    (K : Type) [Field K] [NumberField K] (f n : ℕ) (lo : 6≤f) (hi : f≤10) :
    sharp K n (fun F _ ↦ geomNormal F 4 f (fun M ↦ M.base.Finite ∧ M.genericallyFinite ∧ ¬ramifiedResidualBase M)) :=
  quaternaryFinite_stableSharp_of_tests good budget difference gauss endpoint top K f n lo hi
    (fun _ _ M ↦ M.base.Finite ∧ M.genericallyFinite ∧ ¬ramifiedResidualBase M) (quaternaryFinite_unramifiedSystemTests f)
    (fun _ _ _ _ h ↦ ⟨h.1,h.2.1,Or.inr h.2.2⟩)

end DimensionGrowth
