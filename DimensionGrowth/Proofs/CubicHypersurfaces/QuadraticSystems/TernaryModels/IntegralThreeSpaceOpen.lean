/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.IntegralProjectionPlane
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.SimultaneousGrassmannFrames
import Mathlib.Data.Int.Interval

/-! A general three-space cuts an integral codimension-two projective
component in an irreducible curve. The construction meets any specified
nonempty principal open of the original Grassmann chart. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n s d δ : ℕ}

/-- In every prescribed Grassmann open, an integral codimension-two
projective component of degree at least two has an integral reduced
three-space section. The projection centre is chosen after moving all
finitely many bounded matrix candidates into the prescribed open. -/
theorem integralThreeSpace_inOpen (I : Ideal (Poly k n)) (proj : IsProjectiveIdeal I)
    (degree : DimDegree I d δ) (high : 2 ≤ δ) (codim : d+3=n)
    (e : Fin 4 ⊕ Fin s ≃ Fin n) (A : Poly k (4*s)) (nz : A≠0) :
    ∃ W, eval W A≠0 ∧ (I.map (linearPullback (chartSectionMap e W)).toRingHom).radical.IsPrime := by
  classical
  have size : 4+s=n := by simpa using Fintype.card_congr e
  have dims : 3+s=d+2 := by omega
  let L (M : Matrix (Fin (d+2)) (Fin n) ℤ) := (M.map (Int.castRingHom k)).mulVecLin
  let S : Finset (Matrix (Fin (d+2)) (Fin n) ℤ) := Fintype.piFinset fun _ ↦ Fintype.piFinset fun _ ↦
    Finset.Icc (-(δ:ℤ)) (δ:ℤ)
  let T := {M : S // Function.Surjective (L M.val)}
  have frame (t : T) : ∃ V : Vec k 4 →ₗ[k] Vec k n, Function.Injective V ∧ (L t.val.val).ker ≤ V.range := by
    have h := (L t.val.val).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr t.property,finrank_top,finrank_fin_fun,finrank_fin_fun] at h
    have sum : d+2+finrank k (L t.val.val).ker = n := h
    have one : finrank k (L t.val.val).ker=1 := by omega
    exact projectionPlane_frameContainingKernel (L t.val.val) t.property one dims
  choose V injective center using frame
  obtain ⟨E,compatible⟩ := finiteFrames_moveIntoOpen e A nz V injective
  obtain ⟨F,test⟩ := grassmannFrame_openTest e A
  let J := linearChangeIdeal E I
  have projective : IsProjectiveIdeal J := linearChangeIdeal_projective E I proj
  let _ : J.IsPrime := projective.2.1
  have geometric := conePrime_map_algClosed (algebraMap k (Alg k)) J
  have deg : DimDegree J d δ := linearChangeIdeal_dimDegree E degree
  obtain ⟨M,small,finite,conductor⟩ := boundedBirationalProjection J projective geometric deg (by omega)
  have actual := finiteProjection_inFrameOpen J projective deg high M finite conductor
  have allowed : M ∈ S := by
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Fintype.mem_piFinset.mpr
    intro j
    apply Finset.mem_Icc.mpr
    apply abs_le.mp
    rw [Int.abs_eq_natAbs]
    exact_mod_cast small i j
  let t : T := ⟨⟨M,allowed⟩,actual.1⟩
  obtain ⟨W₀,hit,original⟩ := compatible t
  have start (U : Vec k 4 →ₗ[k] Vec k n) (_ : Function.Injective U) (same : U.range = (V t).range) :
      eval (secantFrameEntries fun i ↦ E (U (Pi.single i 1))) F ≠ 0 := by
    apply (test _).mpr
    refine ⟨W₀,hit,?_⟩
    exact (fourFrame_span_range (E.toLinearMap.comp U)).trans (by rw [LinearMap.range_comp,same,original])
  obtain ⟨U,_,active,prime⟩ := actual.2 codim dims (V t).range
    ((LinearMap.finrank_range_of_inj (injective t)).trans (finrank_fin_fun k)) (center t) E.toLinearMap F start
  obtain ⟨W,good,same⟩ := (test _).mp active
  exact ⟨W,good,integralSection_changeFrame I E U _ (chartSectionMap_injective e W)
    ((fourFrame_span_range (E.toLinearMap.comp U)).symm.trans same) prime⟩

end DimensionGrowth
