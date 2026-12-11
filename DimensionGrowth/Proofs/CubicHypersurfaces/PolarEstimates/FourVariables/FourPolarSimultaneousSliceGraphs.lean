/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarProjectiveGraph
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarHomogenizedGraph
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSmoothSectionSums

/-! The same bounded integer direction gives a smooth pair at infinity
on every offset, a smooth cubic restriction, and smooth projective
closure on the complement of a single bounded-degree offset equation. -/

public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

private theorem fourPolar_pairExpected {k : Type} [Field k] [IsAlgClosed k] {n d : ℕ}
    {Q F : Poly k n} (n₂ : 2≤n) (quad : Q.IsHomogeneous 2) (cubic : F.IsHomogeneous 3)
    (bound : d≤n-2) (sing : dimAtMost (singularCI ![Q,F]) d) :
    Q≠0 ∧ F≠0 ∧ affineDim {x | eval x Q=0 ∧ eval x F=0}=↑(n-2) := by
  have q0 : eval 0 Q=0 := by rw [eval_zero];exact quad.coeff_eq_zero (by simp)
  have f0 : eval 0 F=0 := by rw [eval_zero];exact cubic.coeff_eq_zero (by simp)
  have atOrigin : ∀ i,eval 0 (![Q,F] i)=0 := by simpa [Fin.forall_fin_succ] using And.intro q0 f0
  have cap := dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost sing).trans (by exact_mod_cast bound))
  have expected := equationSystemDimension_of_singular n₂ ![Q,F] atOrigin cap
  have dim : affineDim {x | eval x Q=0 ∧ eval x F=0}=↑(n-2) := by simpa [Fin.forall_fin_succ] using expected
  exact pairSection_expectedDimension n₂ q0 f0 (dimAtMost_of_affineDim_le _ dim.le)

/-- Both graph tests live in specific original coordinate charts.  The
direction is integral in the prime subfield.  No lift of the equation
in the offset variables is needed. -/
theorem fourPolar_simultaneousSmoothFiveGraphs (s : ℕ) :
    ∃ D d : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k], D<ringChar k →
      ∀ (q f : Poly k (5+(s+1))) (Q F : Poly k ((5+(s+1))+1)),
        q.IsHomogeneous 2 → f.IsHomogeneous 3 → Q.IsHomogeneous 2 → F.IsHomogeneous 3 →
        dimAtMost (singularCone f) (s+1:ℕ) → dimAtMost (singularCI ![q,f]) (s+1:ℕ) →
        dimAtMost (singularCI ![Q,F]) (s+1:ℕ) →
        ∃ u : Fin (5*(s+1)) → Fin (D+1),
          let U := fun j ↦ ((u j).val:k)
          let L := chartSectionMap finSumFinEquiv U
          let a := linearPullback L q
          let g := linearPullback L f
          a≠0 ∧ g≠0 ∧ singularCone g⊆{0} ∧
          affineDim {x | eval x a=0 ∧ eval x g=0}=3 ∧ singularCI ![a,g] ⊆ {0} ∧
          ∃ E : Poly k (s+1), E≠0 ∧ E.totalDegree≤d ∧ ∀ z,eval z E≠0 →
            let J := chartSectionMap (fourPolarProjectiveIndex 5 (s+1)) (polarGraphWithOffset U z)
            dimAtMost (singularCI ![linearPullback J Q,linearPullback J F]) 0 := by
  obtain ⟨a,boundary⟩ := fourPolar_projectiveGraphTest 4 s (5+s) 0
  obtain ⟨b,cubic⟩ := graphSection_cubicSmoothPolynomial 4 s (5+s)
  obtain ⟨c,full⟩ := fourPolar_projectiveGraphTest 5 s (5+(s+1)) 0
  refine ⟨(a+b)+c,c,?_⟩
  intro k _ _ large q f Q F qh fh quad cub fs inf proj
  obtain ⟨_,nf,dim⟩ := fourPolar_pairExpected (by omega) qh fh (by omega) inf
  obtain ⟨_,nF,pdim⟩ := fourPolar_pairExpected (by omega) quad cub (by omega) proj
  obtain ⟨A,na,da,atInfinity⟩ := boundary k q f finSumFinEquiv qh fh nf (dimAtMost_of_affineDim_le _ dim.le)
    (by simpa only [Nat.add_zero] using inf)
  obtain ⟨B,nb,db,smoothCubic⟩ := cubic k f finSumFinEquiv fh nf fs
  obtain ⟨C,nc,dc,smoothFull⟩ := full k Q F (fourPolarProjectiveIndex 5 (s+1)) quad cub nF
    (dimAtMost_of_affineDim_le _ pdim.le) (by simpa only [Nat.add_zero] using proj)
  obtain ⟨u,head,E,ne,de,values⟩ := fourPolar_selectDirectionOffset (A*B) C (mul_ne_zero na nb) nc
    ((totalDegree_mul ..).trans (Nat.add_le_add da db)) dc large
  let U (j) := ((u j).val:k)
  rw [map_mul,mul_ne_zero_iff] at head
  have pair := atInfinity U head.1
  have hs := homogeneous_linearPullback (chartSectionMap finSumFinEquiv U) qh
  have hf := homogeneous_linearPullback (chartSectionMap finSumFinEquiv U) fh
  obtain ⟨nzq,nzf,dimZ⟩ := fourPolar_pairExpected (by decide) hs hf (by decide) pair
  refine ⟨u,nzq,nzf,smoothCubic U head.2,by norm_num at dimZ;exact dimZ,
    pairSingular_zeroDim_smooth hs hf pair,E,ne,de,fun z good ↦ ?_⟩
  exact smoothFull (polarGraphWithOffset U z) ((values z).symm.trans_ne good)

end DimensionGrowth
