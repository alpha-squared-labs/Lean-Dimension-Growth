/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.GeometricTransfer
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {K : Type} [Field K] [NumberField K] {n g : ℕ} {F : Poly K n}
  {U : Submodule K (Vec K n)} {z : Fin 4 → Vec K n}

theorem lineLimit (b : Basis (Fin 4) K U) (good : ¬SharpPencil.bad F 4 U)
    (witness : lineWitness (geometric F) (baseSpace U))
    (I : Finset (Submodule K (Vec K n))) (target : ∀ W ∈ I, W ∈ SharpQuartic.onLines F ∧ W ≤ U) :
    I.card ≤ 4*lineCap := by
  let L := liftedFrame b
  let H := linearPullback L (geometric F)
  obtain ⟨hom,irr⟩ := frameProperties good b
  have inj : Function.Injective L := (frameEmbedding_baseChange b).1
  have ran : L.range = baseSpace U := (frameEmbedding_baseChange b).2
  rw [←ran] at witness
  obtain ⟨P,deg,⟨x,_,on,nz⟩,test⟩ := witness.pull inj
  obtain ⟨fin,count⟩ := Result.quarticSectionComponents hom irr on nz
  let back (T : Submodule (Alg K) (Vec (Alg K) 4)) := rationalPart (T.map L)
  have sub : (I : Set _) ⊆ back '' lineCut H P := by
    intro W hw
    obtain ⟨⟨rank,van⟩,le⟩ := target W hw
    let S := (baseSpace W).comap L
    have inside : baseSpace W ≤ L.range := by
      rw [ran]
      exact Submodule.span_mono (Set.image_mono (fun _ hx ↦ le hx))
    have eq : S.map L = baseSpace W := Submodule.map_comap_eq_of_le inside
    have r : finrank (Alg K) S = 2 := by
      rw [(Submodule.equivMapOfInjective _ inj S).finrank_eq,eq,baseSpace_finrank,rank]
    have all (z) (hz : z ∈ S) : eval z H = 0 :=
      (eval_linearPullback ..).trans (baseSpace_vanishesOn W F van _ hz)
    exact ⟨S,⟨r,fun z hz ↦ ⟨all _ hz,test _ ⟨S,r,le_top,hz,all⟩⟩⟩,
      by unfold back;rw [eq,rationalPart_baseSpace]⟩
  rw [←Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard sub (fin.image _)).trans
    ((Set.ncard_image_le fin).trans (count.trans (Nat.mul_le_mul_left _ deg)))

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.quarticLineTest : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {n : ℕ} {F : Poly K n},
    8 ≤ n → geoForm 4 F → (∀ v ∈ vertex F, v = 0) → SharpPlane.lineTest F (frameBudget n)

theorem Result.quarticLineTest : Claim.quarticLineTest := by
  intro K _ _ n F size geo full
  obtain ⟨R,dr,nz,test⟩ := quarticLineWitness size (geo.1.map _) geo.2 (geometricFull full)
  have b : 4*n ≤ frameBudget n := by unfold frameBudget;omega
  have e := exceptionSet (by omega : 1 ≤ 4*n) b (dr.trans (by unfold frameBudget;omega)) nz
  refine ⟨_,e.1,e.2,?_⟩
  intro z ind U good I target many
  by_contra miss
  have witness := test (geometricFrame z) miss
  rw [frameSpace] at witness
  let B := finBasisOfFinrankEq K U (show finrank K U = 4 by
    unfold U;rw [finrank_span_eq_card ind,Fintype.card_fin])
  have le := lineLimit B good witness I target
  unfold frameBudget at many
  omega

end DimensionGrowth
