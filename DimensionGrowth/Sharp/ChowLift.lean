/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ChowGrid
import TauCeti.NumberTheory.Height.Finsupp
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest


theorem signalExtend {K : Type} [Field K] {r : ℕ} (e : Fin (r+1) ≃ ConicTestGrid)
    (Ψ : Poly K 6) :
    extendVec (algebraMap K (Alg K)) (signal e Ψ) = signal e (geometric Ψ) := by
  let ι := algebraMap K (Alg K)
  funext j
  have base : ι ∘ (chowGridPoint (k:=K) (e j)) = chowGridPoint (k:=Alg K) (e j) := by
    ext i
    fin_cases i <;> simp [chowGridPoint,quadraticGridPoint,pluckerSix]
  change ι (eval (chowGridPoint (e j)) Ψ) = eval _ (geometric Ψ)
  rw [MvPolynomial.map_eval,base]
  rfl

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpChowLift : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ A : ℝ, 1 ≤ A ∧
    ∀ {r : ℕ} (e : Fin (r+1) ≃ ConicTestGrid) {S : Set (Vec (Alg K) 4)} {Ψ : Poly K 6},
      smoothConic (K:=K) S → chowConic S Ψ →
      Height.mulHeight (signal e Ψ) ≤ A * coeffHeight Ψ ∧
      ∃ C : PlaneCurve (Alg K), C.pts = S ∧ ∃ b : Alg K, b ≠ 0 ∧
        extendVec (algebraMap K (Alg K)) (signal e Ψ) = b • C.grid e

theorem Result.sharpChowLift : Claim.sharpChowLift := by
  intro K _ _
  obtain ⟨A,one,ht⟩ := chowGrid_height K
  refine ⟨A,one,?_⟩
  rintro r e S Ψ ⟨y,Q,ny,hom,rfl,regular⟩ chow
  refine ⟨(Height.mulHeight_comp_le e (fun i ↦ eval (chowGridPoint i) Ψ)).trans (ht Ψ chow.1),?_⟩
  let ι := algebraMap K (Alg K)
  let m := ι ∘ y
  have n : m ≠ 0 := fun h ↦ ny (funext fun i ↦ ι.injective ((congrFun h i).trans ι.map_zero.symm))
  let D : PlaneCurve (Alg K) := ⟨m,geometric Q,n,hom.map ι,fun z hy hq ↦ regular z ⟨hy,hq⟩⟩
  obtain ⟨J,_,frame,irr⟩ := D.coord
  have zeros := chowConic_contraction_zero_iff y Q hom Ψ chow
  obtain ⟨b,nb,vals⟩ := planeQuadric_tests_proportional m n (geometric Q) (hom.map ι)
    (geometric Ψ) (chow.1.map ι) J frame irr zeros
  refine ⟨D,rfl,b,nb,?_⟩
  rw [signalExtend]
  funext i
  let v : Vec (Alg K) 4 := quadraticGridPoint (e i).1
  let w : Vec (Alg K) 4 := quadraticGridPoint (e i).2
  change eval (pluckerSix v w) (geometric Ψ) = b * eval (pluckerSix v w) D.form
  rw [D.value,vals]

end DimensionGrowth
