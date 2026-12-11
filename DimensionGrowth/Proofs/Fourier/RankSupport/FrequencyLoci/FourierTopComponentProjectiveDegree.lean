/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveAffineDegreePieces
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopSupport
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveAffineDegreePieces
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts

/-! A full-dimensional component of a bounded constructible set has an
affine chart in a projective prime of uniformly bounded degree. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Fourier
open FourierConstructibleCurve
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem chartPoints_closed {k : Type} [Field k] {n : ℕ} (P : Ideal (Poly k (n+1))) :
    zeroLocus k (vanishingIdeal k (chartPoints P)) = chartPoints P := by
  refine Set.Subset.antisymm ?_ (zeroLocus_vanishingIdeal_le _)
  intro x hx g hg
  change eval (Fin.cons 1 x) g = 0
  rw [← firstChart_eval]
  exact hx _ (fun y hy ↦ (firstChart_eval 1 g y).trans (hy _ hg))

/-- The bound depends only on the complexity and the original ambient
dimension. The affine chart is exactly the specified component on all
geometric points, in the original affine coordinates. -/
theorem topComponent_projectiveDegree (b n : ℕ) : ∃ N : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (S C : Set (Vec k n)) (r : ℕ), complexity S b → affineDim S = r → topComponent S C r →
      ∃ (P : Ideal (Poly k (n+1))) (d δ : ℕ), IsProjectiveIdeal P ∧ DimDegree P d δ ∧
        δ ≤ N ∧ C = {x | Fin.cons 1 x ∈ zeroLocus k P} := by
  classical
  obtain ⟨D,complex⟩ := cone_complexity n b
  refine ⟨(n+1)*(D*(D+1)^D),?_⟩
  intro k _ _ S C r cx dim top
  let Q := vanishingIdeal k C
  have minQ : Q ∈ (vanishingIdeal k S).minimalPrimes := topComponent_minimalPrime dim top
  obtain ⟨l,budget,prop,cover⟩ := constructibleCone_nonzeroDegreeCover (cone S) (complex k S cx)
    (fun t _ z hz ↦ cone_scale S t z hz)
  let P (j : Fin l.length) := (l.get j).1
  let J (j : Fin l.length) := vanishingIdeal k (chartPoints (P j))
  obtain ⟨j,below⟩ : ∃ j, J j ≤ Q := by
    by_contra! miss
    choose f mem outside using fun j ↦ not_le_iff_exists_mem_notMem.mp (miss j)
    have prod : ∏ j, f j ∈ vanishingIdeal k S := by
      intro x hx
      obtain ⟨t,ht,live⟩ := cover (Fin.cons 1 x) ⟨x,hx,1,(one_smul _ _).symm⟩ (fun h ↦ one_ne_zero (congrFun h 0))
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ht
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (mem j x live)
    obtain ⟨j,_,bad⟩ := minQ.isPrime.prod_mem_iff.mp (minQ.le prod)
    exact outside j bad
  have parts := prop _ (l.get_mem j)
  have away : X 0 ∉ P j := by
    intro mem
    have null : (1 : Poly k n) ∈ J j := fun x hx ↦ (one_ne_zero (by simpa using hx (X 0) mem : (1:k)=0)).elim
    exact minQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (below null))
  have eq : J j = Q :=
    below.antisymm (minQ.2 ⟨chartPrime parts.2.1 away,chartIdeal_contains S parts.1⟩ below)
  have bound := (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _
    (List.mem_map_of_mem (f := fun t ↦ t.2.2) (l.get_mem j))).trans budget
  refine ⟨P j,(l.get j).2.1,(l.get j).2.2,parts.2.1,parts.2.2.2,bound,?_⟩
  exact top.1.symm.trans ((congrArg (zeroLocus k) eq.symm).trans (chartPoints_closed (P j)))

end DimensionGrowth.Fourier
