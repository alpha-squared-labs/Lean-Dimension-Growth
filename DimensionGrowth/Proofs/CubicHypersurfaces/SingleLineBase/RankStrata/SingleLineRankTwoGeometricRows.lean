/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightPairedEndpointBound
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankTwoGeometricLayers
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneGeometricRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneGeometricRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourTraceRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports

/-! Nonopposite finite-field rows for a mixed rank-two output in a geometric
free frame, with the residual cubic and all mask coordinates retained. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineOrdinaryRuling
open ExceptionalFour (traceRow traceTable layerIndex)

theorem reduced_eq_geometricTwist {k : Type} [Field k] (E : Endpoint k 8 4 4)
    (ind : LinearIndependent (Alg k) E.H) (N : NormalForms k 4 4)
    (over : ∀ i,E.H i=geometric (N.outputs i))
    (mask : ∀ x∈E.normalOpen,(endpointNormalForms E ind).mapValue x≠0) (h l : Vec k 8) :
    let j := algebraMap k (Alg k)
    let u := E.frame (extendVec j h)
    let v := normalCovector E.frame (extendVec j l)
    let w := tangentCovector E.frame (extendVec j l)
    E.reduced h l true = (fixedTwists N (endpointNormalForms E ind) E).geometricTwist (twoEndpointResidualPolynomial (endpointNormalForms E ind))
      (Fin.append u.2 v) (Fin.append u.1 w) := by
  intro j u v w
  let z := Fin.append u.2 v
  let M := endpointNormalForms E ind
  let T := fixedTwists N M E
  have p : front (n:=4) z=u.2 := funext (Fin.append_left u.2 v)
  have freq : back (m:=4) z=v := funext (Fin.append_right u.2 v)
  have domain : (E.reduced h l true).domain 0=T.domain z := by
    ext q
    change _ ↔ q ∈ twoEndpointFiber M (front z) (back z) ∧ front q∈E.normalOpen ∧ front q+front z∈E.normalOpen
    rw [p,freq]
    constructor
    · intro mem
      obtain ⟨sc,left,right,rel⟩ := (pairedEndpoint_reduced_mem E h l q).mp mem
      have inc : _+_+v=0 := rel
      exact ⟨⟨by simpa only [scalars,ite_true,mul_ne_zero_iff,and_assoc] using sc,
        mask _ left,mask _ right,add_eq_zero_iff_eq_neg.mp inc⟩,left,right⟩
    · rintro ⟨inc,left,right⟩
      apply (pairedEndpoint_reduced_mem E h l q).mpr
      refine ⟨by simpa only [scalars,ite_true,mul_ne_zero_iff,and_assoc] using inc.1,
        left,right,?_⟩
      unfold pairedEndpointCoefficient
      exact add_eq_zero_iff_eq_neg.mpr inc.2.2.2
  have same (q) : (E.reduced h l true).value 0 q =
      (T.geometricTwist (twoEndpointResidualPolynomial M) z (Fin.append u.1 w)).value 0 q := by
    have residual := twoEndpointResidualPolynomial_eval (RingHom.id (Alg k)) M z q
    simp only [MvPolynomial.map_id,p] at residual
    have read := fixedTwists_output N M over E z q
    rw [p] at read
    change _ = eval (Fin.append z q) (twoEndpointResidualPolynomial M) + dot (Fin.append u.1 w) (T.D z q)
    rw [residual,read]
    have split (a b c d : Vec (Alg k) 4) : dot (Fin.append a b) (Fin.append c d)=dot a c+dot b d := by
      rw [dot,Fin.sum_univ_add (a:=4) (b:=4)]
      simp [dot,-Fin.natAdd_eq_addNat]
    change _ = _ + dot (Fin.append u.1 w) (Fin.append (back q 1 • M.mapValue (front q+u.2)) (front q))
    rw [split]
    change _ + _ + back q 1*dot u.1 (fun i ↦ eval (front q+u.2) (E.H i)) +
      dot (extendVec j l) (E.frame.symm (0,front q)) = _
    rw [endpoint_dualFrame]
    have scale : dot u.1 (back q 1 • M.mapValue (front q+u.2))=back q 1 * dot u.1 (M.mapValue (front q+u.2)) := dotProduct_smul ..
    rw [scale]
    change _ + _ + _ + (v ⬝ᵥ 0 + w ⬝ᵥ front q) = _
    rw [dotProduct_zero,zero_add]
    dsimp only [M,endpointNormalForms,NormalForms.mapValue,u,j,w]
    rw [add_assoc]
    rfl
  unfold Endpoint.reduced Twists.geometricTwist
  rw [Phase.mk.injEq]
  exact ⟨funext fun _ ↦ domain,funext fun _ ↦ funext same,rfl⟩

set_option maxHeartbeats 1100000 in
theorem geometricNonoppositeRows_of_pairEstimate (H : EtaleData)
    (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H) (a : ℕ) (m : ℝ) (mp : 0 < m) :
    ∃ (C : ℝ) (d p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (E : Endpoint k 8 4 4) (ind : LinearIndependent (Alg k) E.H) (N : NormalForms k 4 4),
      (∀ i,E.H i=geometric (N.outputs i)) → RankTwoModel (endpointNormalForms E ind) →
      (∀ x∈E.normalOpen,(endpointNormalForms E ind).mapValue x≠0) →
      complexity E.openSet a → ∀ (ψ : AddChar k ℂ), ψ≠1 → EndpointOrthogonality.EightPairedEstimate H E ψ m →
      rows (fun y : Vec k (8+8) ↦ E.original ψ (front y) (back y) true) traceTable d C := by
  obtain ⟨b,p,layers⟩ := geometricMaskedLayers H fourier fibre a
  choose c cp count using fun e : Fin 4 ↦ singleLine_pairByDimension 4 a e.val (by decide)
  let C := m+∑ e,c e
  have cm : m≤C := le_add_of_nonneg_right (Finset.sum_nonneg fun e _ ↦ (cp e).le)
  have ce (e : Fin 4) : c e≤C :=
    (Finset.single_le_sum (f:=c) (fun j _ ↦ (cp j).le) (Finset.mem_univ e)).trans
      (le_add_of_nonneg_left mp.le)
  let J := Option (Fin 4 × Fin 13)
  let number : J → Fin 4 := fun s ↦ s.elim 0 (fun z ↦ layerIndex z.1 z.2)
  let R := traceRow ∘ number
  let d := 17+b
  refine ⟨C,16+Fintype.card J*(16+d)+Fintype.card J,max p 3,mp.trans_le cm,?_⟩
  intro k _ _ high E ind N over D mask cx ψ nt estimate
  have three : 3<ringChar k := (le_max_right ..).trans_lt high
  have odd : ringChar k≠2 := by omega
  have nz3 : (3:k)≠0 := fun eq ↦ three.not_ge (Nat.le_of_dvd (by decide : 0<3) ((ringChar.spec k 3).mp (by simpa using eq)))
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr nz3⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  let M := endpointNormalForms E ind
  obtain ⟨localRows,tail⟩ := layers k ((le_max_left ..).trans_lt high) N M E over D cx ψ nt
  let K := Alg k
  let L := normalPair_twistFrame E.frame
  let S : J → Set (Vec K 16) := fun s ↦ s.elim Set.univ
    (fun z ↦ L ⁻¹' geometricStalkLayer H N M E ψ z.1 z.2)
  have sizes : ∀ s,complexity (S s) d := by
    intro s
    rcases s with _|⟨e,i⟩
    · let whole : DimensionGrowth.Chart K 16 := ⟨[],[]⟩
      exact ⟨by dsimp [d];omega,[whole],by simp [d];omega,by simp [whole,DimensionGrowth.Chart.bounded],by simp [S,whole,DimensionGrowth.Chart.carrier]⟩
    · exact (complexity_linearPullback L.toLinearMap (localRows e i).1).enlarge (by dsimp [d];omega)
  have dims : ∀ s,codimAtLeast (S s) (R s).2 := by
    intro s
    rcases s with _|⟨e,i⟩
    · exact Or.inr ⟨by decide,by simp [S,R,number,traceRow,segreNonoppositeRow,affineDim_univ]⟩
    · exact codimAtLeast_surjectivePreimage L.toLinearMap L.surjective (localRows e i).2
  have cap : ∀ s,(R s).2≤16 := fun s ↦ (by decide : ∀ j : Fin 4,(traceRow j).2≤16) (number s)
  let q := residueSize k
  have one : 1≤q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  let V (y : Vec k (8+8)) := E.original ψ (front y) (back y) true
  have cover (y : Vec k (8+8)) : ∃ s,geomGrid (S s) y ∧ ‖V y‖≤C*q^(R s).1 := by
    let h : Vec k 8 := front y
    let l : Vec k 8 := back y
    let A := E.reduced h l true
    let T := fixedTwists N M E
    let P := twoEndpointResidualPolynomial M
    let j := algebraMap k K
    let u := E.frame (extendVec j h)
    let z := Fin.append u.2 (normalCovector E.frame (extendVec j l))
    let w := Fin.append u.1 (tangentCovector E.frame (extendVec j l))
    have eq : A=T.geometricTwist P z w := reduced_eq_geometricTwist E ind N over mask h l
    have frame : L (extendVec j y)=Fin.append z w := normalPair_twistFrame_apply E.frame _
    have dimBound : dimAtMost (A.domain 0) (3:ℕ) := by
      rw [eq]
      exact dimAtMost_subset (fun q (h : q∈T.domain z) ↦ h.1)
        (quaternaryEndpoints_singleLine M D.singleLine D.nonzeroLevels _ _).1
    have use (i : ℕ) (cut : ∀ t>i,H.rank A ψ 0 t=0) : ‖V y‖≤C*q^(2+(i:ℝ)/2) := by
      have est := estimate h l i cut
      exact est.trans (mul_le_mul_of_nonneg_right cm (Real.rpow_nonneg (zero_le_one.trans one) _))
    rcases dimBound with em|⟨e,dim,le⟩
    · have zero := (count 0 k E ind D.singleLine ψ h l nt odd cx (Or.inl em)).2 em
      refine ⟨none,Set.mem_univ _,?_⟩
      change ‖E.original ψ h l true‖≤_
      rw [zero,norm_zero]
      exact mul_nonneg (mp.le.trans cm) (Real.rpow_nonneg (zero_le_one.trans one) _)
    have e_le : (e:ℤ)≤3 := le
    let g : Fin 4 := ⟨e,by omega⟩
    have grade : affineDim (T.domain z)=e := by
      change affineDim (A.domain 0)=_ at dim
      rwa [eq] at dim
    let I := Finset.univ.filter (fun i : Fin 13 ↦ H.rank A ψ 0 i≠0)
    have vanished (t : ℕ) (late : 12 < t) : H.rank A ψ 0 t=0 := by
      rw [eq];exact tail g z grade w t (by omega)
    by_cases hit : I.Nonempty
    · let i := I.max' hit
      have inside : i∈I := Finset.max'_mem _ _
      have nz := (Finset.mem_filter.mp inside).2
      have larger (t : ℕ) (ht : i.val < t) : H.rank A ψ 0 t=0 := by
        by_cases late : 12 < t
        · exact vanished t late
        by_contra ne
        let s : Fin 13 := ⟨t,by omega⟩
        exact (not_le_of_gt ht) (Finset.le_max' I s (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))
      refine ⟨some (g,i),?_,?_⟩
      · change L (extendVec j y)∈geometricStalkLayer H N M E ψ g i
        rw [frame]
        change affineDim (T.domain (front (Fin.append z w)))=g.val ∧
          H.rank (T.geometricTwist P (front (Fin.append z w)) (back (Fin.append z w))) ψ 0 i≠0
        rw [show front (Fin.append z w)=z from funext (Fin.append_left _ _),
          show back (Fin.append z w)=w from funext (Fin.append_right _ _),←eq]
        exact ⟨grade,nz⟩
      · apply SingleLineRankOneQuadric.geometricRow_bound one (mp.le.trans cm) g i _ (use i larger)
        exact (count g k E ind D.singleLine ψ h l nt odd cx (Or.inr ⟨e,dim,le_rfl⟩)).1.trans
          (mul_le_mul_of_nonneg_right (ce g) (pow_nonneg (zero_le_one.trans one) _))
    · refine ⟨none,Set.mem_univ _,?_⟩
      have cut (t : ℕ) (_gt : 3 < t) : H.rank A ψ 0 t=0 := by
        by_cases late : 12 < t
        · exact vanished t late
        by_contra ne
        exact hit ⟨⟨t,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
      convert use 3 cut using 2
      norm_num [R,number,traceRow,segreNonoppositeRow]
  obtain ⟨U,complex,pointwise⟩ := rows_of_finiteSupports R S V C cap sizes dims cover
  refine ⟨U,?_,?_⟩
  · intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    let i : Fin 13 := ⟨3+j.val,by have := j.isLt;omega⟩
    have active : layerIndex 3 i=j := by apply Fin.ext; dsimp [layerIndex,segreLayerRow,i];have := j.isLt;omega
    exact complex _ ((finiteSupportTable_mem R _).mpr ⟨some (3,i),congrArg traceRow active⟩)
  · intro y
    obtain ⟨v,hv,mem,val⟩ := pointwise y
    obtain ⟨s,rfl⟩ := (finiteSupportTable_mem R v).mp hv
    exact ⟨_,List.mem_ofFn.mpr ⟨number s,rfl⟩,mem,val⟩

theorem geometricNonoppositeRows (H : EtaleData) (hEndpointOrthogonality : Claim.nonsplitOrthogonality H)
    (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H) (a : ℕ) :
    ∃ (C : ℝ) (d p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (E : Endpoint k 8 4 4) (ind : LinearIndependent (Alg k) E.H) (N : NormalForms k 4 4),
      (∀ i,E.H i=geometric (N.outputs i)) → RankTwoModel (endpointNormalForms E ind) →
      (∀ x∈E.normalOpen,(endpointNormalForms E ind).mapValue x≠0) →
      complexity E.openSet a → algebraicSet E.openSetᶜ → ∀ (ψ : AddChar k ℂ), ψ≠1 →
      rows (fun y : Vec k (8+8) ↦ E.original ψ (front y) (back y) true) traceTable d C := by
  obtain ⟨r,m,mp,estimate⟩ := DimensionGrowth.EndpointOrthogonality.eightPairedEstimate_of_nonsplit hEndpointOrthogonality a
  obtain ⟨C,d,p,pos,bound⟩ := geometricNonoppositeRows_of_pairEstimate H fourier fibre a m mp
  refine ⟨C,d,max p r,pos,?_⟩
  intro k _ _ high E ind N over D mask size closed ψ nt
  exact bound k ((le_max_left ..).trans_lt high) E ind N over D mask size ψ nt
    (estimate k ((le_max_right ..).trans_lt high) E size closed ψ nt)

end DimensionGrowth.SingleLineOrdinaryRuling
