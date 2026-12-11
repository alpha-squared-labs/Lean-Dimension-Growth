/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightPairedEndpointBound

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneGeometricPair
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneSplitPrime
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourEndpointMask
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourTraceRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourTraceRows
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTraceRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports

/-! The four nonopposite rows on the original finite field, including
the zero displacement, with a geometric adapted frame and residual cubic. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineRankOneQuadric
open ExceptionalFour (traceRow traceTable layerIndex)

private theorem geometricRow_bound {q C x : ℝ} (one : 1≤q) (pos : 0≤C)
    (e : Fin 4) (i : Fin 13) (count : x≤C*q^(2+e.val))
    (weight : x≤C*q^(2+(i.val:ℝ)/2)) : x≤C*q^(traceRow (layerIndex e i)).1 := by
  have qp : 0<q := zero_lt_one.trans_le one
  have q2 : 0<q^2 := pow_pos qp _
  have bound := segreScaledTrace_bound (A:=x/q^2) one pos e.castSucc i
  rw [show x=q^2*(x/q^2) from by field_simp]
  apply bound
  · apply (div_le_iff₀ q2).mpr
    exact count.trans_eq (by change C*q^(2+e.val)=C*q^e.val*q^2;rw [pow_add];ring)
  · apply (div_le_iff₀ q2).mpr
    exact weight.trans_eq (by rw [Real.rpow_add qp,Real.rpow_two];ring)

set_option maxHeartbeats 1100000 in
theorem geometricNonoppositeRows_of_pairEstimate (H : EtaleData)
    (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H) (a : ℕ) (m : ℝ) (mp : 0 < m) :
    ∃ (C : ℝ) (d p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (E : Endpoint k 8 4 4), E.H=forms (Alg k) → E.normalOpen⊆{x | x 1≠0} →
      complexity E.openSet a → ∀ (ψ : AddChar k ℂ), ψ≠1 → EndpointOrthogonality.EightPairedEstimate H E ψ m →
      rows (fun y : Vec k (8+8) ↦ E.original ψ (front y) (back y) true) traceTable d C := by
  obtain ⟨b,p,layers⟩ := geometricMaskedLayers H fourier fibre a
  choose c cp count using fun e : Fin 4 ↦ geometricPairByDimension a e.val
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
  intro k _ _ high E outputs mask cx ψ nt estimate
  have three : 3<ringChar k := (le_max_right ..).trans_lt high
  have odd : ringChar k≠2 := by omega
  have nz3 : (3:k)≠0 := fun eq ↦ three.not_ge (Nat.le_of_dvd (by decide : 0<3) ((ringChar.spec k 3).mp (by simpa using eq)))
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr nz3⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨localRows,tail⟩ := layers k ((le_max_left ..).trans_lt high) E cx mask ψ nt
  let K := Alg k
  let L := normalPair_twistFrame E.frame
  let S : J → Set (Vec K 16) := fun s ↦ s.elim Set.univ
    (fun z ↦ L ⁻¹' geometricStalkLayer H E ψ z.1 z.2)
  have sizes : ∀ s,complexity (S s) d := by
    intro s
    rcases s with _|⟨e,i⟩
    · let whole : Chart K 16 := ⟨[],[]⟩
      exact ⟨by dsimp [d];omega,[whole],by simp [d];omega,by simp [whole,Chart.bounded],by simp [S,whole,Chart.carrier]⟩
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
    let T := fixedTwists E
    let P := twoEndpointResidualPolynomial (normal E.G E.cubic)
    let j := algebraMap k K
    let u := E.frame (extendVec j h)
    let z := Fin.append u.2 (normalCovector E.frame (extendVec j l))
    let w := Fin.append u.1 (tangentCovector E.frame (extendVec j l))
    have eq : A=T.geometricTwist P z w := reduced_eq_geometricTwist E outputs mask h l
    have frame : L (extendVec j y)=Fin.append z w := normalPair_twistFrame_apply E.frame _
    have dimBound := dimAtMost_subset (endpoint_pairDomain E outputs
      (fun _ hx ↦ mask hx) h l)
      ((masked_fibre_dimensions E.G E.cubic).1 _ _)
    have use (i : ℕ) (cut : ∀ t>i,H.rank A ψ 0 t=0) : ‖V y‖≤C*q^(2+(i:ℝ)/2) := by
      have est := estimate h l i cut
      exact est.trans (mul_le_mul_of_nonneg_right cm (Real.rpow_nonneg (zero_le_one.trans one) _))
    rcases dimBound with em|⟨e,dim,le⟩
    · have zero := (count 0 k E outputs cx ψ nt odd h l (Or.inl em)).2 em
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
      · change L (extendVec j y)∈geometricStalkLayer H E ψ g i
        rw [frame]
        change affineDim (T.domain (front (Fin.append z w)))=g.val ∧
          H.rank (T.geometricTwist P (front (Fin.append z w)) (back (Fin.append z w))) ψ 0 i≠0
        rw [show front (Fin.append z w)=z from funext (Fin.append_left _ _),
          show back (Fin.append z w)=w from funext (Fin.append_right _ _),←eq]
        exact ⟨grade,nz⟩
      · apply geometricRow_bound one (mp.le.trans cm) g i _ (use i larger)
        exact (count g k E outputs cx ψ nt odd h l (Or.inr ⟨e,dim,le_rfl⟩)).1.trans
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
      ∀ (E : Endpoint k 8 4 4), E.H=forms (Alg k) → E.normalOpen⊆{x | x 1≠0} →
      complexity E.openSet a → algebraicSet E.openSetᶜ → ∀ (ψ : AddChar k ℂ), ψ≠1 →
      rows (fun y : Vec k (8+8) ↦ E.original ψ (front y) (back y) true) traceTable d C := by
  obtain ⟨r,m,mp,estimate⟩ := DimensionGrowth.EndpointOrthogonality.eightPairedEstimate_of_nonsplit hEndpointOrthogonality a
  obtain ⟨C,d,p,pos,bound⟩ := geometricNonoppositeRows_of_pairEstimate H fourier fibre a m mp
  refine ⟨C,d,max p r,pos,?_⟩
  intro k _ _ high E outputs mask size closed ψ nt
  exact bound k ((le_max_left ..).trans_lt high) E outputs mask size ψ nt
    (estimate k ((le_max_right ..).trans_lt high) E size closed ψ nt)

/-- Uniform projective count on the entire geometric mixed rank-one
quadric branch of the single-line count with surface image, with every original vertex retained. -/
theorem sharpOfGeometricFibreRanks (good : Claim.goodReduction) (H : EtaleData)
    (hEndpointOrthogonality : Claim.nonsplitOrthogonality H) (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H) :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F _ ↦ singularCodim F 3 ∧ presentation (geometric F)) := by
  refine sharpOfOriginalRows good (originalRows_of_openGeometricEndpoint ?_)
  intro a
  obtain ⟨C,d,p,pos,bound⟩ := geometricNonoppositeRows H hEndpointOrthogonality fourier fibre a
  exact ⟨C,d,p,pos,fun k _ _ high E outputs mask cx _ closed ↦ bound k high E outputs mask cx closed⟩

end DimensionGrowth.SingleLineRankOneQuadric
