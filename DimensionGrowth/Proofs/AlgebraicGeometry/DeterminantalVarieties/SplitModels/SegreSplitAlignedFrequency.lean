/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitAlignedChart
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! The normalized proportional-output estimate for the split matrix
section. Three independent linear frequencies control each piece. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

def segreAlignedTwist (a : k) (d w : Vec k 4) : Option Bool → Vec k 3
  | none => ![w 0,w 2,d 0]
  | some false => ![w 0,w 2+a*d 0,w 3+a*d 1]
  | some true => ![w 2,w 0+a*d 0,w 1+a*d 2]

def segreAlignedFrequency (a : k) (o : Option Bool) : Vec k (4+4) →ₗ[k] Vec k 3 where
  toFun z := segreAlignedTwist a (front z) (back z) o
  map_add' x y := by
    rcases o with _|s
    · funext i; fin_cases i <;> rfl
    · cases s <;> funext i <;> fin_cases i <;> simp [segreAlignedTwist,front,back,mul_add] <;> ring
  map_smul' b x := by
    rcases o with _|s
    · funext i; fin_cases i <;> rfl
    · cases s <;> funext i <;> fin_cases i <;> simp [segreAlignedTwist,front,back,mul_add] <;> ring

theorem segreAlignedFrequency_onto (a : k) (o : Option Bool) : Function.Surjective (segreAlignedFrequency a o) := by
  intro v
  have lift (d w : Vec k 4) (value : segreAlignedTwist a d w o=v) : ∃ z,segreAlignedFrequency a o z=v := by
    refine ⟨Fin.append d w,?_⟩
    change segreAlignedTwist _ (front _) (back _) _=_
    rwa [show front (Fin.append d w)=d from funext (Fin.append_left d w),show back (Fin.append d w)=w from funext (Fin.append_right d w)]
  rcases o with _|s
  · exact lift ![v 2,0,0,0] ![v 0,0,v 1,0] (funext fun i ↦ by fin_cases i <;> rfl)
  · cases s
    · exact lift 0 ![v 0,0,v 1,v 2] (funext fun i ↦ by fin_cases i <;> simp [segreAlignedTwist])
    · exact lift 0 ![v 1,v 2,v 0,0] (funext fun i ↦ by fin_cases i <;> simp [segreAlignedTwist])

theorem segreAlignedFrequency_codim [Infinite k] (a : k) (o : Option Bool) :
    codimAtLeast {z | segreAlignedFrequency a o z=0} 3 := by
  let L := segreAlignedFrequency a o
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (segreAlignedFrequency_onto a o),finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have cap : affineDim (L.ker : Set (Vec k (4+4)))≤5 := (subspace_affineDim L.ker).le.trans
    (by exact_mod_cast (show finrank k L.ker≤5 by omega))
  exact Or.inr ⟨by decide,cap⟩

private def alignedConstant (a : k) (d : Vec k 4) : Option Bool → k
  | none => 0
  | some _ => a*d 0

private theorem alignedPhase (a : k) (d w : Vec k 4) (o : Option Bool) (z : Vec k 3)
    (hit : segreAlignedOpen a (o,z)) :
    segrePairPhase (segreAlignedShift k) d w (segreAlignedParameter a (o,z))=
      alignedConstant a d o+dot (segreAlignedTwist a d w o) z := by
  rcases o with _|s
  · rcases hit with ⟨_,pu,_,pv,_⟩
    simp [segrePairPhase,segreAlignedParameter,segreAlignedShift,segreFourValues,dot,Fin.sum_univ_four,Fin.sum_univ_three,
      segreAlignedTwist,alignedConstant]
    field_simp;ring
  · rcases hit with ⟨_,_,pu,_⟩
    cases s <;> simp [segrePairPhase,segreAlignedParameter,segreAlignedShift,segreFourValues,dot,Fin.sum_univ_four,Fin.sum_univ_three,
      segreAlignedTwist,alignedConstant] <;> field_simp <;> ring

def segreSplitPairSum [Fintype k] (ψ : AddChar k ℂ) (p W d w : Vec k 4) : ℂ :=
  ∑ v : k × k × Vec k 4,if segrePairOpen p W v then ψ (segrePairPhase p d w v) else 0

/-- The unnormalized sum in displacement-adapted binary bases. At
zero output the central chart is the whole fibre. -/
theorem segreSplitAligned_pairBound [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1) (a : k) (d w : Vec k 4) :
    let S := segreSplitPairSum ψ (segreAlignedShift k) (segreAlignedOutput a) d w
    ‖S‖≤3*(residueSize k)^3 ∧
      ((∀ o,o=none ∨ a≠0 → segreAlignedTwist a d w o≠0) → ‖S‖≤24*(residueSize k)^2) := by
  let localSum (o : Option Bool) := ∑ z : Vec k 3,if segreAlignedOpen a (o,z) then
    ψ (alignedConstant a d o+dot (segreAlignedTwist a d w o) z) else 0
  have chart : segreSplitPairSum ψ (segreAlignedShift k) (segreAlignedOutput a) d w=∑ o,localSum o := by
    symm
    unfold localSum segreSplitPairSum
    rw [←Fintype.sum_prod_type (f:=fun v : Option Bool × Vec k 3 ↦ if segreAlignedOpen a v then ψ (alignedConstant a d v.1+dot (segreAlignedTwist a d w v.1) v.2) else 0),←Finset.sum_filter,←Finset.sum_filter]
    apply Finset.sum_bij' (fun x _ ↦ segreAlignedParameter a x) (fun y _ ↦ segreAlignedDecode y)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,segreAlignedParameter_valid a x (Finset.mem_filter.mp hx).2⟩)
      (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,(segreAlignedParameter_cover a y (Finset.mem_filter.mp hy).2).1⟩)
      (fun x hx ↦ segreAlignedParameter_decode a x (Finset.mem_filter.mp hx).2)
      (fun y hy ↦ (segreAlignedParameter_cover a y (Finset.mem_filter.mp hy).2).2)
    rintro ⟨o,z⟩ hz
    exact congrArg ψ (alignedPhase a d w o z (Finset.mem_filter.mp hz).2).symm
  dsimp only
  rw [chart]
  have sumBound (b : ℝ) (each : ∀ o,‖localSum o‖≤b) : ‖∑ o,localSum o‖≤3*b := by
    apply (norm_sum_le ..).trans
    exact (Finset.sum_le_sum fun o _ ↦ each o).trans_eq (by simp)
  constructor
  · apply sumBound
    intro o
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _ : Vec k 3,(1:ℝ) := Finset.sum_le_sum fun z _ ↦ by split_ifs <;> simp [AddChar.norm_apply]
      _ = _ := by simp [Vec,residueSize]
  · intro active
    refine (sumBound (8*(residueSize k)^2) ?_).trans_eq (by ring)
    rintro (_|s)
    · simpa only [localSum,segreAlignedOpen,alignedConstant,zero_add] using
        segreSplitAligned_centralSum ψ nt a _ (active none (Or.inl rfl))
    · by_cases na : a≠0
      · simpa only [localSum,segreAlignedOpen,alignedConstant,and_iff_right na] using
          (segreSplitAligned_sideSum ψ nt _ (active (some s) (Or.inr na)) (a*d 0)).trans
          (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ)≤8) (sq_nonneg _))
      · simp [localSum,segreAlignedOpen,na];positivity

/-- The actual normalized scalar piece in an adapted residue frame. -/
theorem segreSplitAligned_scalarPiece [Fintype k] {n : ℕ} (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 4 × Vec k 4))
    (form : ∀ d x,eval (e.symm (d,x)) F=dot d (segreFourValues x)) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h l : Vec k n) (a : k) (shift : (e h).2=segreAlignedShift k) (freq : -normalCovector e l=segreAlignedOutput a) :
    let S := scalarPiece ψ F {x | segreFourValues (e x).2≠0} (fun _ _ b r ↦ b*r*(b+r)≠0) h l
    ‖S‖≤3*(residueSize k)^5 ∧
      ((∀ o,o=none ∨ a≠0 → segreAlignedTwist a (e h).1 (tangentCovector e l) o≠0) → ‖S‖≤24*(residueSize k)^4) := by
  intro S
  let q := residueSize k
  let T := segreSplitPairSum ψ (segreAlignedShift k) (segreAlignedOutput a) (e h).1 (tangentCovector e l)
  have norm : ‖S‖=q^2*‖T‖ := by
    dsimp only [S]
    rw [segreSplit_scalarPiece_coordinates F e form ψ nt h l,shift,freq,norm_mul,norm_pow,Complex.norm_natCast]
    rfl
  have bound := segreSplitAligned_pairBound ψ nt a (e h).1 (tangentCovector e l)
  rw [norm]
  exact ⟨(mul_le_mul_of_nonneg_left bound.1 (sq_nonneg q)).trans_eq (by change q^2*(3*q^3)=3*q^5;ring),
    fun active ↦ (mul_le_mul_of_nonneg_left (bound.2 active) (sq_nonneg q)).trans_eq (by change q^2*(24*q^2)=24*q^4;ring)⟩

end DimensionGrowth
