/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.TernaryOutputs.NineTernaryDirectionCount
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldFibrePolars

/-! Assemble the actual three light coordinates, two middle coordinates,
and four heavy coordinates in the arithmetic quotient equation. On each
regular source the high-coordinate solution fibre is a translate of the
kernel of the evaluated ternary quadrics. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

def nineTernaryCoordinates {k : Type} (σ : Equiv.Perm (Fin 9))
    (t : Vec k 3) (v : Vec k 2) (h : Vec k 4) : Vec k 9 :=
  Fin.append (Fin.append t v) h ∘ σ.symm

/-- Translate in all four heavy variables at once. The same ternary
output gives the normal covector for every value of the two middle
variables. -/
theorem nineTernaryCoordinates_difference {k : Type} [Field k] [CharZero k] {G : Poly k 9}
    (hom : G.IsHomogeneous 3) {w : Vec ℝ 9} (weights : normalWeights G w)
    (σ : Equiv.Perm (Fin 9)) (high : ∀ i : Fin 4,1/2<w (σ (Fin.natAdd 5 i)))
    (Q : Fin 4 → Poly k 3)
    (output : ∀ i,rename (fun j : Fin 3 ↦ σ (j.castAdd 6)) (Q i)=pderiv (σ (Fin.natAdd 5 i)) G)
    (t : Vec k 3) (v : Vec k 2) (h z : Vec k 4) :
    eval (nineTernaryCoordinates σ t v h) G-eval (nineTernaryCoordinates σ t v z) G =
      (fun i ↦ eval t (Q i)) ⬝ᵥ (h-z) := by
  let top (i : Fin 4) := σ (Fin.natAdd 5 i)
  let point (u : Vec k 4) := nineTernaryCoordinates σ t v u
  have hi (u : Vec k 4) (i : Fin 4) : point u (top i)=u i := by
    simp [point,nineTernaryCoordinates,top]
  have front (u : Vec k 4) (i : Fin 5) : point u (σ (i.castAdd 4))=Fin.append t v i := by
    simp [point,nineTernaryCoordinates]
  have light (j : Fin 3) : point z (σ (j.castAdd 6))=t j := by
    have eq : j.castAdd 6 = (j.castAdd 2).castAdd 4 := rfl
    rw [eq,front,Fin.append_left]
  have value (i : Fin 4) : eval (point z) (pderiv (top i) G) = eval t (Q i) := by
    rw [← output i,eval_rename]
    exact congrArg (fun a : Vec k 3 ↦ eval a (Q i)) (funext light)
  have diff := heavyFibre_eval_sub hom weights top (σ.injective.comp (Fin.natAdd_injective 4 5)) high
    (z:=point h) (y:=point z) (by
      intro j out
      obtain ⟨i,rfl⟩ := σ.surjective j
      cases i using Fin.addCases (m:=5) (n:=4) with
      | left i => rw [front,front]
      | right i => exact (out ⟨i,rfl⟩).elim)
  rw [diff]
  simp only [fibrePolarMap,Fintype.linearCombination_apply,smul_eq_C_mul,map_sum,map_mul,eval_C,
    Function.comp_apply,Pi.sub_apply,hi,value,dotProduct]
  exact Finset.sum_congr rfl (fun i _ ↦ mul_comm ..)

/-- Count a regular direction slice of the zeros of the actual cubic
equation. Its only arithmetic input beyond the coordinate widths is
the number of different source lines and output hyperplanes. -/
theorem nineTernary_regularDirectionSlice (K : Type) [Field K] [NumberField K] :
    ∃ C > (0:ℝ), ∀ (B D T J A : ℝ), 1≤B → 1≤D → 1≤T → T≤D*B^(26/25:ℝ) → 1≤J → 0≤A →
      ∀ (G : Poly K 9) (w : Vec ℝ 9) (σ : Equiv.Perm (Fin 9)) (Q : Fin 4 → Poly K 3),
      G.IsHomogeneous 3 → normalWeights G w → (∀ i : Fin 4,1/2<w (σ (Fin.natAdd 5 i))) →
      (∀ i,rename (fun j : Fin 3 ↦ σ (j.castAdd 6)) (Q i)=pderiv (σ (Fin.natAdd 5 i)) G) →
      ∀ I : Set (Submodule K (Vec K 3) × Submodule K (Vec K 4)),
      CardBound I (A*min (T^3) (J^(5/2:ℝ))) →
      (∀ i∈I,finrank K i.1=1 ∧ T≤planeHeight i.1 ∧ finrank K i.2=3 ∧ J≤planeHeight i.2) →
      CardBound {a : Vec K 3 × Vec K 2 × Vec K 4 |
        a.1∈integralBox K 3 (D*B^(26/25:ℝ)) ∧ a.2.1∈integralBox K 2 (D*B^(69/50:ℝ)) ∧
        a.2.2∈integralBox K 4 (D*B^(44/25:ℝ)) ∧ eval (nineTernaryCoordinates σ a.1 a.2.1 a.2.2) G=0 ∧
        ∃ i∈I,a.1∈i.1 ∧ i.2=(dotProductEquiv K (Fin 4) (fun j ↦ eval a.1 (Q j))).ker}
        (C*A*D^7*B^(1239/125:ℝ)) := by
  classical
  obtain ⟨c,cp,slices⟩ := nineTernary_directionSlice K
  refine ⟨2*c,by positivity,?_⟩
  intro B D T J A big unit ht tu hj a G w σ Q hom weights high output I count heights
  let U := D*B^(26/25:ℝ)
  let V := D*B^(69/50:ℝ)
  let W := D*B^(44/25:ℝ)
  have side (r : ℝ) (h : 0≤r) : 1≤D*B^r := one_le_mul_of_one_le_of_one_le unit (Real.one_le_rpow big h)
  let zero (t : Vec K 3) (v : Vec K 2) (h : Vec K 4) := eval (nineTernaryCoordinates σ t v h) G=0
  let origin (_ : I) (t : Vec K 3) (v : Vec K 2) :=
    if h : ∃ z, zero t v z then h.choose else (0 : Vec K 4)
  have bound := slices U V W T J A ht tu (side _ (by norm_num)) (side _ (by norm_num)) hj a I count heights origin
  apply (bound.weaken ?_).subset
  · rintro ⟨t,v,h⟩ ⟨tl,vm,hh,on,i,ii,tr,ker⟩
    let α : I := ⟨i,ii⟩
    let z := origin α t v
    have existsZero : ∃ z,zero t v z := ⟨h,on⟩
    have oz : zero t v z := by simpa only [z,origin,dite_eq_left existsZero] using existsZero.choose_spec
    have d := nineTernaryCoordinates_difference hom weights σ high Q output t v h z
    have vanish : (fun j ↦ eval t (Q j)) ⬝ᵥ (h-z)=0 := d.symm.trans (by
      rw [show eval (nineTernaryCoordinates σ t v h) G=0 from on,show eval (nineTernaryCoordinates σ t v z) G=0 from oz,sub_zero])
    refine ⟨α,tr,tl,vm,?_,hh⟩
    change h-z ∈ i.2
    exact ker ▸ vanish
  · have algebra := nineTernary_directionSlice_powers (B:=B) (D:=D) (U:=U) (V:=V) (W:=W)
      big unit (side _ (by norm_num)) (side _ (by norm_num)) (side _ (by norm_num)) le_rfl le_rfl le_rfl
    calc c*A*(U^3*V^2*W^2+U^(9/5:ℝ)*V^2*W^3) ≤ c*A*(2*D^7*B^(1239/125:ℝ)) :=
           mul_le_mul_of_nonneg_left algebra (mul_nonneg cp.le a)
         _ = _ := by ring

end DimensionGrowth
