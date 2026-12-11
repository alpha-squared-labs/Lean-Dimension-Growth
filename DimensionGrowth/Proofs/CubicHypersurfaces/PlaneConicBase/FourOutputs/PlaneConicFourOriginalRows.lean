/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourOriginalSupports
import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricConstructiblePhaseRank

/-! The original finite-field character and all sixteen shift and frequency
coordinates give the six numerical rows used at the quarter scale. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.PlaneConicFour
open EllipticArtinSchreier

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000 in
/-- From either geometric alternative, the original sixteen displacement and
frequency coordinates satisfy the six quarter-scale rows. -/
theorem originalRows_of_retainedStrata (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (b c s : ℕ) :
    let H := base.withGeometricRanks ι
    ∃ (a p₀ : ℕ) (C : ℝ),0<C ∧ (finiteSupportTable originalRow).length≤a ∧
    ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (E : Endpoint k 8 4 4) (ind : LinearIndependent (Alg k) E.H),complexity E.openSet b → algebraicSet E.openSetᶜ →
      RetainedStrata E ind s →
      ∀ (S T : Set (Vec (Alg k) 16)),complexity S c → codimAtLeast S 2 → complexity T c → codimAtLeast T 6 →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → boundaryRankSupport H E ind S T ψ →
      rows (fun y : Vec k (8+8) ↦ E.original ψ (front y) (back y) true) (finiteSupportTable originalRow) a C := by
  classical
  intro H
  obtain ⟨d,p,layers⟩ := fourierLayers_of_retainedStrata H fourier (geometricRanks_fibre base ι) 8 b
  obtain ⟨r,C,pos,count⟩ := orth b
  let B := 64+2*d+s+2*c
  refine ⟨16+Fintype.card (Fin 6)*(16+B)+Fintype.card (Fin 6),max 2 (max p r),C,pos,by simp [finiteSupportTable],?_⟩
  intro k _ _ high E ind size closed strata S T cs ds ct dt ψ nt boundary
  let K := Alg k
  let j := algebraMap k K
  have odd : ringChar k≠2 := by omega
  let _ : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero j).mpr (Ring.two_ne_zero odd)⟩
  let M := endpointNormalForms E ind
  obtain ⟨_,g⟩ := layers k (by omega) E ind s size strata
  obtain ⟨V,W,U,_,_,cu,_,_,du,geom⟩ := strata
  obtain ⟨Q,sur,read⟩ := normalPair_parameterProjection E.frame
  let L := normalPair_twistFrame E.frame
  let Z := originalSupports H E ind ψ Q U S T
  have costs := originalSupports_bounded H E ind ψ Q sur U S T cu du cs ds ct dt (g ψ nt)
  apply rows_of_finiteSupports (n:=8) (b:=B) originalRow Z _ C _
    (fun i ↦ (costs i).1) (fun i ↦ (costs i).2)
  · intro y
    let h := front (n:=8) y
    let l := back (m:=8) y
    let u := E.frame (extendVec j h)
    let v := normalCovector E.frame (extendVec j l)
    let z := Fin.append u.2 v
    let w := Fin.append u.1 (tangentCovector E.frame (extendVec j l))
    let X := LinePoint.retained E.normalOpen u.2 (twoEndpointFiber M u.2 v)
    let P := E.reduced h l true
    let G := LinePoint.retainedPhase M E z w
    let active (i : ℕ) := H.rank P ψ 0 i≠0
    let m := Nat.findGreatest active 8
    have mcap : m≤8 := Nat.findGreatest_le _
    have qt : Q (extendVec j y)=z := read _
    have lt_ : L (extendVec j y)=Fin.append z w := normalPair_twistFrame_apply E.frame _
    have hd : front (n:=4) z=u.2 := funext (Fin.append_left _ _)
    have tl : back (m:=4) z=v := funext (Fin.append_right _ _)
    have degree (i : ℕ) (hi : 0 < i) (nz : H.rank G ψ 0 i≠0) : ∃ e : ℕ,e≤4 ∧ i≤2*e ∧ affineDim X=e :=
      retainedRank_degree base ι E ind size odd ψ h l i hi (geom u.2 v).1 nz
    have above (i : ℕ) (late : m < i) : H.rank P ψ 0 i=0 := by
      by_cases le : i≤8
      · exact not_not.mp (Nat.findGreatest_is_greatest (P:=active) late le)
      by_contra nz
      rcases boundary y i (by omega) nz with nz|⟨_,_⟩|⟨_,_⟩
      · obtain ⟨e,cap,lower,_⟩ := degree i (by omega) nz
        omega
      all_goals omega
    have amp (i : Fin 6) (hm : m≤originalCut i) :
        ‖E.original ψ h l true‖≤C*residueSize k^(originalRow i).1 := by
      have hbound := count k (by omega) 8 4 4 E size.1 size closed ψ h l true (originalCut i) nt (fun t ht ↦ above t (hm.trans_lt ht))
      norm_num [originalRow] at hbound ⊢
      exact hbound
    by_cases low : m≤3
    · exact ⟨0,Set.mem_univ _,amp 0 low⟩
    have nz : active m := Nat.findGreatest_of_ne_zero (P:=active) rfl (by omega)
    rcases boundary y m (by omega) nz with retained|⟨one,hs⟩|⟨two,ht⟩
    · obtain ⟨e,cap,twice,ed⟩ := degree m (by omega) retained
      have hit : extendVec j y∈L ⁻¹' LinePoint.geometricDegreeSupport H M E ψ e m := by
        change L (extendVec j y)∈LinePoint.geometricDegreeSupport H M E ψ e m
        rw [lt_]
        simp only [LinePoint.geometricDegreeSupport,joint,Set.mem_ofPred_eq,Fin.append_left,Fin.append_right,hd,tl]
        exact ⟨ed,retained⟩
      have four (eq : e=4) : extendVec j y∈Q ⁻¹' U := by
        change Q (extendVec j y)∈U
        rw [qt]
        by_contra outside
        have le := affineDim_le_of_dimAtMost ((geom u.2 v).2.2.1 outside)
        change affineDim X≤3 at le
        rw [ed,eq] at le
        exact (by decide : ¬((4:ℕ):WithBot ℕ∞)≤3) le
      by_cases high : 7 ≤ m
      · obtain rfl : e=4 := by omega
        rcases (show m=7 ∨ m=8 by omega) with eq|eq
        · rw [eq] at hit
          exact ⟨4,hit,amp 4 eq.le⟩
        · rw [eq] at hit
          exact ⟨5,hit,amp 5 eq.le⟩
      by_cases top : e=4
      · exact ⟨3,Or.inl (Or.inr (four top)),amp 3 (show m≤6 by omega)⟩
      rcases (show m=4 ∨ m=5 ∨ m=6 by omega) with hm|hm|hm <;> rw [hm] at hit
      · rcases (show e=2 ∨ e=3 by omega) with rfl|rfl
        · exact ⟨1,Or.inl (Or.inl (Or.inl hit)),amp 1 hm.le⟩
        · exact ⟨1,Or.inl (Or.inl (Or.inr hit)),amp 1 hm.le⟩
      · obtain rfl : e=3 := by omega
        exact ⟨2,Or.inl (Or.inl hit),amp 2 hm.le⟩
      · obtain rfl : e=3 := by omega
        exact ⟨3,Or.inl (Or.inl hit),amp 3 hm.le⟩
    · exact ⟨1,Or.inr (Or.inl hs),amp 1 one⟩
    · exact ⟨3,Or.inr ht,amp 3 two⟩
  intro i
  fin_cases i <;> decide

set_option maxHeartbeats 1400000 in
theorem genericOriginalRows (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (b c : ℕ) :
    let H := base.withGeometricRanks ι
    ∃ (a p₀ : ℕ) (C : ℝ),0<C ∧ (finiteSupportTable originalRow).length≤a ∧
    ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (E : Endpoint k 8 4 4) (D : ProjectedFrame E),complexity E.openSet b → algebraicSet E.openSetᶜ →
      ∀ (S T : Set (Vec (Alg k) 16)),complexity S c → codimAtLeast S 2 → complexity T c → codimAtLeast T 6 →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → boundaryRankSupport H E D.independent S T ψ →
      rows (fun y : Vec k (8+8) ↦ E.original ψ (front y) (back y) true) (finiteSupportTable originalRow) a C := by
  obtain ⟨s,geometry⟩ := genericRetainedGeometry 8 b
  obtain ⟨a,p,C,pos,len,estimate⟩ := originalRows_of_retainedStrata base ι orth fourier b c s
  refine ⟨a,max 2 p,C,pos,len,?_⟩
  intro k _ _ high E D size closed S T cs ds ct dt ψ nt boundary
  have odd : ringChar k≠2 := by omega
  let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  exact estimate k (by omega) E D.independent size closed
    (geometry k E D.independent D.e D.J D.A D.N D.symm D.positive D.injective D.restriction
      D.projected D.axis D.outputs D.plane D.excluded size D.generic) S T cs ds ct dt ψ nt boundary

end DimensionGrowth.PlaneConicFour
