/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveJointLayers
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveNonoppositeTopSupport
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveJointLayers
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTopSupportGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricConstructiblePhaseRank

/-! The complete five-row nonopposite estimate at the original marked conic endpoint.
Both scalars lie in the residue field. The top support uses the ordinary and special
quadric levels in the same eighteen displacement and frequency coordinates. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.PlaneConicFive
open EllipticArtinSchreier

private theorem threefoldBase {k : Type} [Field k] {n b : ℕ} (E : Endpoint k n 5 4) (A : Mat (Alg k) 3)
    (out : ∀ x,(fun i ↦ eval x (E.H i))=planeConicFiveValues A x)
    (marked : ∀ x∈E.normalOpen,x 0≠0) (size : complexity E.openSet b) (h l : Vec k n)
    (dim : affineDim ((E.reduced h l true).domain 0)=3) :
    let p := (E.frame (extendVec (algebraMap k (Alg k)) h)).2
    let v := normalCovector E.frame (extendVec (algebraMap k (Alg k)) l)
    let U := -(v 1)/(p 0)^2
    ∀ j : Fin 4,v j.succ= -U*(p 0*p j) := by
  obtain ⟨q,mem,off⟩ : ∃ q∈(E.reduced h l true).domain 0,q∉planeConicFiveRegularCentre E h l := by
    by_contra! sub
    have small := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost
      (planeConicFive_nonoppositeRegularDimension E A out size h l))
    rw [dim] at small
    exact (by decide : ¬(3:WithBot ℕ∞)≤2) small
  exact (planeConicFive_nonoppositeZeroCentre E A out marked h l q mem off).2.2.1

set_option maxHeartbeats 850000 in
theorem markedNonoppositeRows (endpoint : Claim.endpointInjection) (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (b : ℕ) :
    ∃ (c p₀ : ℕ) (C : ℝ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (E : Endpoint k 9 5 4) (A : Mat (Alg k) 3), A.IsSymm → 1≤A.rank →
        (∀ x,(fun i ↦ eval x (E.H i))=planeConicFiveValues A x) → E.normalOpen={x | x 0≠0} →
        complexity E.openSet b → ∀ (ψ : AddChar k ℂ),ψ≠1 →
        rows (fun y : Vec k (9+9) ↦ E.original ψ (front y) (back y) true)
          (List.ofFn conicRow) c C := by
  let H := base.withGeometricRanks ι
  obtain ⟨a,p,stalk⟩ := markedStalkSupport endpoint H fourier (geometricRanks_fibre base ι)
  obtain ⟨s,support⟩ := planeConicFive_zeroCentreSupports
  obtain ⟨d,layers⟩ := layers_bounded a s
  obtain ⟨r,C,pos,est⟩ := planeConicFive_nonoppositeAmplitude base ι orth b
  refine ⟨18+Fintype.card (Fin 5)*(18+(18+d))+Fintype.card (Fin 5),max 2 (max p r),C,pos,?_⟩
  intro k _ _ high E A sym rank out mask size ψ nt
  let K := Alg k
  let j := algebraMap k K
  have odd : ringChar k≠2 := by omega
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero j).mpr (Ring.two_ne_zero odd)⟩
  have marked (x) (hx : x∈E.normalOpen) : x 0≠0 := by rwa [mask] at hx
  obtain ⟨V,W,cv,cw,dv,dw,loc⟩ := support K (E.H 0) (E.quad 0).totalDegree_le
  have st := stalk k (by omega) A E.G E.cubic ψ nt
  let L := normalPair_twistFrame E.frame
  let Z := markedLayers H A E.G ψ V W
  let S (i : Fin 5) := L ⁻¹' Z i
  have sizes := layers k H A E.G ψ V W cv cw dv dw (fun e i ↦ (st e i).1)
  have cx (i) : complexity (S i) (18+d) := complexity_linearPullback L.toLinearMap (sizes i).1
  have cod (i) : codimAtLeast (S i) (conicRow i).2 := codimAtLeast_surjectivePreimage L.toLinearMap L.surjective (sizes i).2
  let F (y : Vec k (9+9)) := E.original ψ (front y) (back y) true
  have cover (y : Vec k (9+9)) : ∃ i,geomGrid (S i) y ∧ ‖F y‖≤C*residueSize k^(conicRow i).1 := by
    let h := front (n:=9) y
    let l := back (m:=9) y
    let displacement := E.frame (extendVec j h)
    let v := normalCovector E.frame (extendVec j l)
    let z := Fin.append displacement.2 v
    let w := Fin.append displacement.1 (tangentCovector E.frame (extendVec j l))
    let U := -(v 1)/(displacement.2 0)^2
    let phase := E.reduced h l true
    let D := phase.domain 0
    have eq : phase=pairPhase A E.G z w := reduced_eq_pairPhase E A out mask h l
    have dom : D=pairDomain A z := congrArg (fun P : Phase k 0 PairPoint ↦ P.domain 0) eq
    have frame : L (extendVec j y)=Fin.append z w := normalPair_twistFrame_apply E.frame _
    have hit (i : Fin 5) (inside : Fin.append z w∈Z i) : geomGrid (S i) y := by
      change L (extendVec j y)∈Z i
      rwa [frame]
    have amp := est k (by omega) E A sym rank out mask size h l ψ nt
    have dim : dimAtMost D 3 := planeConicFive_nonoppositeDimension E A sym rank out marked size h l
    have degree (i : ℕ) (hi : 0 < i) (live : H.rank phase ψ 0 i≠0) :
        ∃ e : ℕ,e≤3 ∧ i≤2*e ∧ affineDim D=e := by
      rcases dim with empty|⟨e,ed,cap⟩
      · exact False.elim (live (E.geometricRanks_reduced_above_dimension h l true ⟨b,size⟩ base odd ι ψ
          (d:=0) (Or.inl empty) (by omega)))
      refine ⟨e,by omega,?_,ed⟩
      exact le_of_not_gt (fun late ↦ live (E.geometricRanks_reduced_above_dimension h l true ⟨b,size⟩ base odd ι ψ
        (d:=e) (Or.inr ⟨e,ed,le_rfl⟩) late))
    have above (i : ℕ) (hi : 6 < i) : H.rank phase ψ 0 i=0 :=
      E.geometricRanks_reduced_above_dimension h l true ⟨b,size⟩ base odd ι ψ dim hi
    let T := stalkLayer H A E.G ψ
    let R (i : ℕ) := {t | H.rank (pairPhase A E.G z t) ψ 0 i≠0}
    have slice (e i : ℕ) (ed : affineDim D=e) : {t | Fin.append z t∈T e i}=R i := by
      ext t
      change (affineDim (pairDomain A (front (n:=9) (Fin.append z t)))=e ∧
        H.rank (pairPhase A E.G (front (Fin.append z t)) (back (Fin.append z t))) ψ 0 i≠0) ↔ _
      rw [show front (Fin.append z t)=z from funext (Fin.append_left _ _),
        show back (Fin.append z t)=t from funext (Fin.append_right _ _),←dom,ed]
      exact and_iff_right rfl
    have inside (e i : ℕ) (ed : affineDim D=e) (nz : H.rank phase ψ 0 i≠0) : Fin.append z w∈T e i := by
      change w∈{t | Fin.append z t∈T e i}
      rw [slice e i ed]
      change H.rank (pairPhase A E.G z w) ψ 0 i≠0
      rwa [←eq]
    have cost (e i : ℕ) (ed : affineDim D=e) : codimAtLeast (R i) (i-e) :=
      ((st e i).2 z (dom ▸ ed)).1
    have baseAt (ed : affineDim D=3) : z∈V ∧
        (v 0+U*quad A (Fin.tail displacement.2)=0 → z∈W) := by
      have mem := loc displacement.2 v U (threefoldBase E A out marked size h l ed)
      exact ⟨mem.1,fun special ↦ mem.2 (by
        simpa only [show eval displacement.2 (E.H 0)=quad A (Fin.tail displacement.2) from congrFun (out _) 0] using special)⟩
    by_cases six : H.rank phase ψ 0 6≠0
    · obtain ⟨e,cap,lower,ed⟩ := degree 6 (by decide) six
      obtain rfl : e=3 := by omega
      have here := inside 3 6 ed six
      refine ⟨4,hit 4 ?_,?_⟩
      · change Fin.append z w∈cutLayer (T 3 6) V 5 ∪ cutLayer (T 3 6) W 6
        by_cases special : v 0+U*quad A (Fin.tail displacement.2)=0
        · right
          apply cutMem here ((baseAt ed).2 special)
          rw [slice 3 6 ed]
          exact segreDim_of_codim (cost 3 6 ed)
        · left
          apply cutMem here (baseAt ed).1
          rw [slice 3 6 ed]
          apply segreDim_of_codim (j:=4)
          apply ((st 3 6).2 z (dom ▸ ed)).2 rfl 4
          intro C top
          have dirs := planeConicFive_threefoldDirections E A out marked size h l D Set.Subset.rfl
            (E.reducedDomain_constructible h l true ⟨b,size⟩) ed special C (dom ▸ top)
          have coef : pairOutputs A z=planeConicFiveEndpointCoefficients E h := by
            funext u
            simp only [pairOutputs,planeConicFiveEndpointCoefficients,out,
              show front (n:=5) z=displacement.2 from funext (Fin.append_left _ _),displacement,j,K]
          change 4≤finrank K (outputDirections (pairOutputs A z) C)
          rwa [coef]
      · convert amp.2 6 (by decide) (by decide) above using 2; norm_num [conicRow]
    have noSix : H.rank phase ψ 0 6=0 := not_not.mp six
    have aboveFive (i : ℕ) (hi : 5 < i) : H.rank phase ψ 0 i=0 := by
      rcases (show i=6 ∨ 6 < i by omega) with rfl|gt
      · exact noSix
      · exact above _ gt
    by_cases five : H.rank phase ψ 0 5≠0
    · obtain ⟨e,cap,lower,ed⟩ := degree 5 (by decide) five
      obtain rfl : e=3 := by omega
      refine ⟨3,hit 3 (cutMem (inside 3 5 ed five) (baseAt ed).1 ?_),?_⟩
      · rw [slice 3 5 ed]
        exact segreDim_of_codim (cost 3 5 ed)
      · convert amp.2 5 (by decide) (by decide) aboveFive using 2; norm_num [conicRow]
    have aboveFour (i : ℕ) (hi : 4 < i) : H.rank phase ψ 0 i=0 := by
      rcases (show i=5 ∨ 5 < i by omega) with rfl|gt
      · exact not_not.mp five
      · exact aboveFive _ gt
    by_cases four : H.rank phase ψ 0 4≠0
    · obtain ⟨e,cap,lower,ed⟩ := degree 4 (by decide) four
      have bound := amp.2 4 (by decide) (by decide) aboveFour
      rcases (show e=2 ∨ e=3 by omega) with rfl|rfl
      · refine ⟨1,hit 1 (cutMem (inside 2 4 ed four) (Set.mem_univ _) ?_),?_⟩
        · rw [slice 2 4 ed]
          exact segreDim_of_codim (cost 2 4 ed)
        · convert bound using 2; norm_num [conicRow]
      · refine ⟨2,hit 2 ?_,?_⟩
        · change front (Fin.append z w)∈V
          rw [show front (Fin.append z w)=z from funext (Fin.append_left _ _)]
          exact (baseAt ed).1
        · convert bound using 2; norm_num [conicRow]
    refine ⟨0,hit 0 (Set.mem_univ _),?_⟩
    have aboveThree (i : ℕ) (hi : 3 < i) : H.rank phase ψ 0 i=0 := by
      rcases (show i=4 ∨ 4 < i by omega) with rfl|gt
      · exact not_not.mp four
      · exact aboveFour _ gt
    convert amp.2 3 (by decide) (by decide) aboveThree using 2; norm_num [conicRow]
  obtain ⟨U,cU,covers⟩ := rows_of_finiteSupports conicRow S F C (by decide) cx cod cover
  refine ⟨U,fun a ha ↦ cU a ((finiteSupportTable_mem _ _).mpr (List.mem_ofFn.mp ha)),?_⟩
  intro y
  obtain ⟨r,hr,mem,val⟩ := covers y
  exact ⟨r,List.mem_ofFn.mpr ((finiteSupportTable_mem _ _).mp hr),mem,val⟩

end DimensionGrowth.PlaneConicFive
