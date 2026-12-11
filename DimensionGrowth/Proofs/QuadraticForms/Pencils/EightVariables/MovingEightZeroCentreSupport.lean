/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRegularStrata
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The six stationary frequencies and the ratio equation at the zero centre
form a single bounded-complexity incidence in the original joint coordinates. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth.MovingEightZeroCentre
open MovingEightPair (extendPencil)
variable {k : Type} [Field k]

private theorem weights_homogeneous (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i, (b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2) (i : Fin 8) :
    (weights P b H i).IsHomogeneous 2 := by
  have xx (i j : Fin 8) : (X i * X j : Poly k 8).IsHomogeneous 2 :=
    (isHomogeneous_X k i).mul (isHomogeneous_X k j)
  have term (i j : Fin 2) :
      ((X 3*C (P.M₀ i j)+X 4*C (P.M₁ i j))*X ((![6,7] : Fin 2 → Fin 8) j) : Poly k 8).IsHomogeneous 2 :=
    by
      rw [mul_comm (X 3) (C _), mul_comm (X 4) (C _)]
      exact (((isHomogeneous_X k 3).C_mul _).add ((isHomogeneous_X k 4).C_mul _)).mul (isHomogeneous_X k _)
  have dx (i : Fin 2) : (2 * ∑ j : Fin 2,
      (X 3*C (P.M₀ i j)+X 4*C (P.M₁ i j))*X ((![6,7] : Fin 2 → Fin 8) j) : Poly k 8).IsHomogeneous 2 := by
    rw [Fin.sum_univ_two, ←map_ofNat (C : k →+* Poly k 8)]
    exact ((term i 0).add (term i 1)).C_mul _
  fin_cases i
  · exact (xx 3 5).add (IsHomogeneous.rename_isHomogeneous (hb 0))
  · exact (xx 4 5).add (IsHomogeneous.rename_isHomogeneous (hb 1))
  · exact IsHomogeneous.rename_isHomogeneous hH
  · exact isHomogeneous_zero ..
  · exact isHomogeneous_zero ..
  · exact (xx 0 3).add (xx 1 4)
  · exact (dx 0).add (IsHomogeneous.rename_isHomogeneous (P.bquad 0))
  · exact (dx 1).add (IsHomogeneous.rename_isHomogeneous (P.bquad 1))

/-- The incidence uses one auxiliary scalar. Projecting it leaves a complexity
bound independent of the cubic, its adapted presentation and the field. -/
theorem exceptional_complexity :
    ∃ c, ∀ (k : Type) [Field k] [IsAlgClosed k] (F : Poly k 8) (P : Pencil k 2)
      (b : Fin 2 → Poly k 2) (H : Poly k 2), F.IsHomogeneous 3 → (∀ i, (b i).IsHomogeneous 2) →
      H.IsHomogeneous 2 → complexity (exceptional F P b H) c := by
  let origin : Fin 16 → Fin 17 := Fin.castSucc
  let primal (i : Fin 8) := origin (i.castAdd 8)
  let dual (i : Fin 8) := origin (i.natAdd 8)
  obtain ⟨c,project⟩ := constructibleCoordinateImage_bound 17 16 (17+9+1) origin
  refine ⟨c,?_⟩
  intro k _ _ F P b H hom hb hH
  let W i := rename primal (weights P b H i)
  let V : Fin 8 → Poly k 17 := frequency W (X 16) (X (dual 3)) (X (dual 4))
  let eqn i := X (dual i) - V i
  let ratio : Poly k 17 := 2*X 16*rename primal F + ∑ i : Fin 8, X (dual i)*X (primal i)
  let chart : Chart k 17 := ⟨ratio :: List.ofFn eqn, []⟩
  have price (i : Fin 8) : (W i).totalDegree ≤ 2 :=
    (totalDegree_rename_le ..).trans (weights_homogeneous P b H hb hH i).totalDegree_le
  have cost (i : Fin 8) : (-X 16 * W i : Poly k 17).totalDegree ≤ 3 :=
    (totalDegree_mul ..).trans (by rw [totalDegree_neg,totalDegree_X]; linarith [price i])
  have small (i : Fin 8) : (V i).totalDegree ≤ 3 := by
    fin_cases i <;> first | exact cost _ | exact (totalDegree_X ..).le.trans (by decide)
  have eqDegree (i : Fin 8) : (eqn i).totalDegree ≤ 9 :=
    (totalDegree_sub ..).trans (max_le ((totalDegree_X ..).le.trans (by decide)) ((small i).trans (by decide)))
  have ratioDegree : ratio.totalDegree ≤ 9 := by
    apply (totalDegree_add ..).trans (max_le ?_ ?_)
    · have lead := totalDegree_mul (2*X 16 : Poly k 17) (rename primal F)
      have first : (2*X 16 : Poly k 17).IsHomogeneous 1 := by
        rw [←map_ofNat (C : k →+* Poly k 17)]
        exact (isHomogeneous_X k _).C_mul _
      exact lead.trans ((Nat.add_le_add first.totalDegree_le (totalDegree_rename_le primal F |>.trans hom.totalDegree_le)).trans (by decide))
    · apply (totalDegree_finsetSum ..).trans (Finset.sup_le ?_)
      exact fun i _ ↦ ((isHomogeneous_X k (dual i)).mul (isHomogeneous_X k (primal i))).totalDegree_le.trans (by decide)
  have bounded : chart.bounded 9 := by
    simp only [chart,Chart.bounded,List.length_cons,List.length_ofFn,List.length_nil,add_zero,
      List.append_nil,List.mem_cons,List.mem_ofFn]
    exact ⟨by decide,fun f h ↦ h.elim (fun eq ↦ eq ▸ ratioDegree) (fun ⟨i,eq⟩ ↦ eq ▸ eqDegree i)⟩
  have member (y : Vec k 17) :
      y ∈ chart.carrier ↔ (y ∘ dual = frequency (fun i ↦ eval (y ∘ primal) (weights P b H i))
        (y 16) (y (dual 3)) (y (dual 4)) ∧ 2*y 16*eval (y ∘ primal) F + dot (y ∘ dual) (y ∘ primal) = 0) := by
    have val (i : Fin 8) : eval y (V i) = frequency (fun j ↦ eval (y ∘ primal) (weights P b H j))
        (y 16) (y (dual 3)) (y (dual 4)) i := by
      fin_cases i <;> simp [V,W,frequency,eval_rename]
    simp only [chart,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_cons,List.forall_mem_ofFn_iff,
      List.not_mem_nil,false_implies,forall_const,and_true,ratio,eqn,map_add,map_mul,map_sub,map_ofNat,
      map_sum,eval_X,eval_rename,val,sub_eq_zero,funext_iff,dot,Function.comp_apply]
    tauto
  have projected : (fun y : Vec k 17 ↦ y ∘ origin) '' chart.carrier = exceptional F P b H := by
    ext z
    constructor
    · rintro ⟨y,inside,rfl⟩
      exact ⟨y 16,(member y).mp inside⟩
    · rintro ⟨u,frequencies,flat⟩
      let y : Vec k 17 := Fin.snoc (α:=fun _ : Fin 17 ↦ k) z u
      have pr : y ∘ origin = z := funext fun i ↦ Fin.snoc_castSucc (α:=fun _ : Fin 17 ↦ k) u z i
      have last : y 16 = u := Fin.snoc_last ..
      refine ⟨y,(member y).mpr ?_,pr⟩
      rw [last]
      have y₁ : y ∘ primal = front (n:=8) z := congrArg (fun x : Vec k 16 ↦ front (n:=8) x) pr
      have y₂ : y ∘ dual = back (m:=8) z := funext fun i ↦ congrFun pr (i.natAdd 8)
      change y ∘ dual = frequency _ u ((y ∘ dual) 3) ((y ∘ dual) 4) ∧ _
      simpa only [y₁,y₂] using And.intro frequencies flat
  exact projected ▸ project k chart.carrier (Chart.complexity_carrier bounded)

/-- A rational exceptional pair gives a geometric exceptional pair by extending
the same scalar witness, including when the stationary equations are degenerate. -/
theorem exceptional_extend {K : Type} [Field K] (ι : k →+* K) (F : Poly k 8) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (z : Vec k 16) (inside : z ∈ exceptional F P b H) :
    extendVec ι z ∈ exceptional (MvPolynomial.map ι F) (extendPencil ι P) (fun i ↦ MvPolynomial.map ι (b i))
      (MvPolynomial.map ι H) := by
  let h : Vec k 8 := front (n:=8) z
  let l : Vec k 8 := back (m:=8) z
  obtain ⟨u,frequencyEq,flat⟩ := inside
  have mapped (i : Fin 8) : weights (extendPencil ι P) (fun j ↦ MvPolynomial.map ι (b j))
      (MvPolynomial.map ι H) i = MvPolynomial.map ι (weights P b H i) := by
    fin_cases i <;> simp [weights,extendPencil,map_rename]
  refine ⟨ι u,?_,?_⟩
  · change extendVec ι l = frequency (fun i ↦ eval (ι ∘ h) _) _ _ _
    simp_rw [mapped,←MvPolynomial.map_eval]
    change l=frequency _ _ _ _ at frequencyEq
    funext i
    have component := congrArg ι (congrFun frequencyEq i)
    fin_cases i <;> simpa [frequency,extendVec,back] using component
  · change 2*ι u*eval (ι ∘ h) (MvPolynomial.map ι F)+dot (extendVec ι l) (extendVec ι h)=0
    rw [←MvPolynomial.map_eval]
    change 2*u*eval h F + dot l h = 0 at flat
    simpa only [dot,extendVec,map_zero,map_sum,map_add,map_mul,map_ofNat] using congrArg ι flat

end DimensionGrowth.MovingEightZeroCentre
