/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCommonCritical
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSimultaneousSliceGraphs
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarProjectiveGraph
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSimultaneousSliceGraphs

/-! Simultaneous projective and infinity graph transversality for the
second codimension-four polar row. A separate rank-zero incidence excludes common
critical points of the two restricted forms on a general offset. -/

public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

private theorem commonCritical_smul {k : Type} [Field k] {n a : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous (a+1)) {x : Vec k n} (hx : x∈singularCone F) (t : k) : t • x∈singularCone F := by
  refine ⟨(hom.eval_smul t x).trans (by rw [hx.1,mul_zero]),fun i ↦ ?_⟩
  rw [(show (pderiv i F).IsHomogeneous a from hom.pderiv).eval_smul,hx.2 i,mul_zero]

/-- No nonzero point of the common critical scheme is introduced by a
general graph. The degree bound is fixed over all geometric fields and
all inputs with the stated dimension. -/
theorem fourPolar_commonCriticalGraphTest (r s n : ℕ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (Q F : Poly k (n+1))
      (e : Fin (r+1) ⊕ Fin (s+1) ≃ Fin (n+1)),
      Q.IsHomogeneous 2 → F.IsHomogeneous 3 → F≠0 →
      dimAtMost {x | eval x Q=0 ∧ eval x F=0} ((n+1)-2:ℕ) →
      dimAtMost (fourPolarCommonCritical Q F) (s+1:ℕ) →
      ∃ P : Poly k ((r+1)*(s+1)), P≠0 ∧ P.totalDegree≤D ∧ ∀ W, eval W P≠0 →
        let L := chartSectionMap e W
        fourPolarCommonCritical (linearPullback L Q) (linearPullback L F)⊆{0} := by
  let d := max (n+1+1) 3
  obtain ⟨a,cut⟩ := graphSection_fibrePolynomial r (s+1) (n+1) (d+d) 0 (Nat.succ_pos _)
  obtain ⟨b,pure⟩ := graphSection_pureCubicNormal r s n
  obtain ⟨c,mixed⟩ := graphSection_conormalPolynomial r s (n+1)
  refine ⟨a+b+c,?_⟩
  intro k _ _ Q F e quad cubic nz proper critical
  let U := (singularChart Q).meet (singularChart F)
  have bound : U.bounded (d+d) := Chart.bounded_meet
    (singularChart_bounded_general (quad.totalDegree_le.trans (by decide))) (singularChart_bounded_general cubic.totalDegree_le)
  have spec : U.carrier=fourPolarCommonCritical Q F := by
    ext x
    rw [show U=(singularChart Q).meet (singularChart F) from rfl,Chart.meet_mem,singularChart_carrier,singularChart_carrier]
    rfl
  obtain ⟨A,na,da,ac⟩ := cut k U e bound (by simpa only [spec,Nat.add_zero] using critical)
  obtain ⟨B,nb,db,pur⟩ := pure k F e cubic nz
  obtain ⟨C,nc,dc,mix⟩ := mixed k Q F e quad cubic proper
  refine ⟨A*B*C,mul_ne_zero (mul_ne_zero na nb) nc,(totalDegree_mul ..).trans
    (Nat.add_le_add ((totalDegree_mul ..).trans (Nat.add_le_add da db)) dc),?_⟩
  intro W hit L y hy
  change y=0
  by_contra ny
  let x := L y
  have nx : x≠0 := fun zero ↦ ny (chartSectionMap_injective e W (zero.trans L.map_zero.symm))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nx
  have hx : x∈chartSection e W := chartVector_mem e W y
  simp only [map_mul,mul_ne_zero_iff] at hit
  have tang (G : Poly k (n+1)) (hg : y∈singularCone (linearPullback L G)) :
      eval x G=0 ∧ chartInHyperplane e W (gradientAt G x) := by
    obtain ⟨van,orth⟩ := (singular_linearPullback_iff L G y).mp hg
    exact ⟨van,(chartInHyperplane_iff ..).mpr fun t ht ↦ orth t ((chartSectionMap_range e W).ge ht)⟩
  obtain ⟨qx,qt⟩ := tang Q hy.1
  obtain ⟨fx,ft⟩ := tang F hy.2
  have qzero : gradientAt Q x=0 := by
    simpa only [zero_smul,add_zero] using mix W hit.2 x hx nx qx fx 0 (by simpa using qt)
  have fzero := pur W hit.1.2 x hx nx fx ft
  have dim := ac W hit.1.1
  rw [spec] at dim
  apply puncturedLine_positiveDim _ x i hi _ dim
  intro t _
  have graph : t • x∈chartSection e W := by
    rw [←chartSectionMap_range] at hx ⊢
    exact Submodule.smul_mem _ t hx
  exact ⟨⟨commonCritical_smul (a:=1) quad ⟨qx,fun j ↦ congrFun qzero j⟩ t,
    commonCritical_smul (a:=2) cubic ⟨fx,fun j ↦ congrFun fzero j⟩ t⟩,graph⟩

/-- The direction is integral in the prime subfield and is chosen once.
Outside one bounded-degree equation in the offsets, both the isolated
singularity bound and the common-critical exclusion hold. -/
theorem fourPolar_simultaneousIsolatedGraphs (r s : ℕ) (hr : 2≤r) :
    ∃ D d : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k], D<ringChar k →
      ∀ (q f : Poly k ((r+1)+(s+1))) (Q F : Poly k (((r+1)+(s+1))+1)),
        q.IsHomogeneous 2 → f.IsHomogeneous 3 → Q.IsHomogeneous 2 → F.IsHomogeneous 3 →
        dimAtMost (singularCone f) (s+1:ℕ) → dimAtMost (singularCI ![q,f]) (s+2:ℕ) →
        dimAtMost (singularCI ![Q,F]) (s+2:ℕ) → dimAtMost (fourPolarCommonCritical Q F) (s+1:ℕ) →
        ∃ u : Fin ((r+1)*(s+1)) → Fin (D+1),
          let U := fun j ↦ ((u j).val:k)
          let L := chartSectionMap finSumFinEquiv U
          let a := linearPullback L q
          let g := linearPullback L f
          a≠0 ∧ g≠0 ∧ singularCone g⊆{0} ∧
          affineDim {x | eval x a=0 ∧ eval x g=0}=↑((r+1)-2) ∧ dimAtMost (singularCI ![a,g]) 1 ∧
          ∃ E : Poly k (s+1), E≠0 ∧ E.totalDegree≤d ∧ ∀ z,eval z E≠0 →
            let J := chartSectionMap (fourPolarProjectiveIndex (r+1) (s+1)) (polarGraphWithOffset U z)
            dimAtMost (singularCI ![linearPullback J Q,linearPullback J F]) 1 ∧
            fourPolarCommonCritical (linearPullback J Q) (linearPullback J F)⊆{0} := by
  obtain ⟨a,boundary⟩ := fourPolar_projectiveGraphTest r s ((r+1)+s) 1
  obtain ⟨b,cubic⟩ := graphSection_cubicSmoothPolynomial r s ((r+1)+s)
  obtain ⟨c,full⟩ := fourPolar_projectiveGraphTest (r+1) s ((r+1)+(s+1)) 1
  obtain ⟨d,common⟩ := fourPolar_commonCriticalGraphTest (r+1) s ((r+1)+(s+1))
  refine ⟨(a+b)+(c+d),c+d,?_⟩
  intro k _ _ large q f Q F qh fh quad cub fs inf proj critical
  obtain ⟨_,nf,dim⟩ := fourPolar_pairExpected (d:=s+2) (by omega) qh fh (by omega) inf
  obtain ⟨_,nF,pdim⟩ := fourPolar_pairExpected (d:=s+2) (by omega) quad cub (by omega) proj
  obtain ⟨A,na,da,atInfinity⟩ := boundary k q f finSumFinEquiv qh fh nf (dimAtMost_of_affineDim_le _ dim.le) inf
  obtain ⟨B,nb,db,smoothCubic⟩ := cubic k f finSumFinEquiv fh nf fs
  let e := fourPolarProjectiveIndex (r+1) (s+1)
  obtain ⟨C,nc,dc,isolated⟩ := full k Q F e quad cub nF (dimAtMost_of_affineDim_le _ pdim.le) proj
  obtain ⟨V,nv,dv,noCommon⟩ := common k Q F e quad cub nF (dimAtMost_of_affineDim_le _ pdim.le) critical
  obtain ⟨u,head,E,ne,de,values⟩ := fourPolar_selectDirectionOffset (A*B) (C*V) (mul_ne_zero na nb) (mul_ne_zero nc nv)
    ((totalDegree_mul ..).trans (Nat.add_le_add da db)) ((totalDegree_mul ..).trans (Nat.add_le_add dc dv)) large
  let U (j) := ((u j).val:k)
  rw [map_mul,mul_ne_zero_iff] at head
  have pair := atInfinity U head.1
  have hs := homogeneous_linearPullback (chartSectionMap finSumFinEquiv U) qh
  have hf := homogeneous_linearPullback (chartSectionMap finSumFinEquiv U) fh
  obtain ⟨nzq,nzf,dimZ⟩ := fourPolar_pairExpected (d:=1) (by omega) hs hf (by omega) pair
  refine ⟨u,nzq,nzf,smoothCubic U head.2,dimZ,pair,E,ne,de,fun z good ↦ ?_⟩
  have h := (values z).symm.trans_ne good
  rw [map_mul,mul_ne_zero_iff] at h
  exact ⟨isolated _ h.1,noCommon _ h.2⟩

/-- Five active variables in the second displacement stratum. -/
theorem fourPolar_simultaneousIsolatedFiveGraphs (s : ℕ) :
    ∃ D d : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k], D<ringChar k →
      ∀ (q f : Poly k (5+(s+1))) (Q F : Poly k ((5+(s+1))+1)),
        q.IsHomogeneous 2 → f.IsHomogeneous 3 → Q.IsHomogeneous 2 → F.IsHomogeneous 3 →
        dimAtMost (singularCone f) (s+1:ℕ) → dimAtMost (singularCI ![q,f]) (s+2:ℕ) →
        dimAtMost (singularCI ![Q,F]) (s+2:ℕ) → dimAtMost (fourPolarCommonCritical Q F) (s+1:ℕ) →
        ∃ u : Fin (5*(s+1)) → Fin (D+1),
          let U := fun j ↦ ((u j).val:k)
          let L := chartSectionMap finSumFinEquiv U
          let a := linearPullback L q
          let g := linearPullback L f
          a≠0 ∧ g≠0 ∧ singularCone g⊆{0} ∧
          affineDim {x | eval x a=0 ∧ eval x g=0}=3 ∧ dimAtMost (singularCI ![a,g]) 1 ∧
          ∃ E : Poly k (s+1), E≠0 ∧ E.totalDegree≤d ∧ ∀ z,eval z E≠0 →
            let J := chartSectionMap (fourPolarProjectiveIndex 5 (s+1)) (polarGraphWithOffset U z)
            dimAtMost (singularCI ![linearPullback J Q,linearPullback J F]) 1 ∧
            fourPolarCommonCritical (linearPullback J Q) (linearPullback J F)⊆{0} := by
  exact fourPolar_simultaneousIsolatedGraphs 4 s (by decide)

end DimensionGrowth
