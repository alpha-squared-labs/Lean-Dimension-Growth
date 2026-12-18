/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoShortSection
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.SmallSectionVertexProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimensionInduction

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoCount
public import DimensionGrowth.Sharp.StrictProjective
public import DimensionGrowth.Sharp.StableInduction
import DimensionGrowth.Results
import Mathlib.Tactic

/-! Exact endpoint. Adapted from CodimensionTwoCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpFamily SharpHeavy


def Claim.cubicCodimTwo : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 9 ≤ n →
    sharp K n (fun F _ ↦ singularCodim F 2)

theorem Result.cubicCodimTwo : Claim.cubicCodimTwo := by
  intro K _ _
  let P := fun n (F : Poly K n) ↦ singularCodim F 2
  refine SharpFamily.induction K P ?_ ?_
  · intro n m F G L onto geo eq cod
    exact ((surjectiveQuotient_singularGeometry L onto geo eq).1 2).mp cod
  intro n hn
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨D,hd,height⟩ := sharpCodimTwoHeight K n hn
  obtain ⟨M,hm,points⟩ := SharpPlane.smallProjective K n D (1/100) hd (by norm_num) (by norm_num) (by omega)
  obtain ⟨c,hc,estimate⟩ := join (ternaryQuadricsOrRankOneSection K n) points
  refine ⟨M,hm,c,hc,?_⟩
  rintro F geo B big ⟨cod,rank,low,free⟩
  apply estimate F geo B big
  change singularCodim F 2 at cod
  rcases codimTwo_descendedCases quadraticIdealOfSpan geo cod with base | normals | ⟨H,_,Z,A,R,_,_,_,_,width,rk,flag⟩
  · omega
  · exact Or.inl (Or.inr normals)
  have noShort : shortFree F B := fun v hv ↦ free v ⟨hv.1,hv.2.1,
    fun i w ↦ (hv.2.2 i w).trans (le_mul_of_one_le_left (by linarith) hm)⟩
  obtain ⟨E,inv,large,bound⟩ := height F B H A _ R geo (by omega) (by linarith) noShort low flag width rk
  have normal : ¬singularCodim F 1 := by
    rintro ⟨b,dimB,nb⟩
    obtain ⟨a,dimA,na⟩ := cod
    have eq : a=b := by exact_mod_cast dimA.symm.trans dimB
    omega
  exact Or.inr ⟨normal,low,free,H,E,inv,by omega,bound⟩

end DimensionGrowth
