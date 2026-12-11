/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointOriginalRowSupports
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointCriticalRanks
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointOriginalFourierBounds
import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricConstructiblePhaseRank
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseNonoppositeRows

/-! The complete nonopposite transform on the original residue field for
the five- and six-output case with a base line and isolated points. Both
endpoint masks and the scalar normalization are the original ones. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.LinePoint
open EllipticArtinSchreier

private theorem retainedDimension {K : Type} [Field K] {m d : ℕ} {S T : Set (Vec K m)} (sub : T⊆S)
    (cap : dimAtMost S (d+1:ℕ)) (high : ¬dimAtMost S d) (boundary : dimAtMost (S \ T) d) :
    affineDim T=(d+1:ℕ) := by
  apply (attainedDimension (j:=d) (dimAtMost_subset sub cap) ?_).2
  intro small
  apply high (dimAtMost_subset _ (dimAtMost_union small boundary))
  intro x hx
  by_cases on : x∈T
  · exact Or.inl on
  · exact Or.inr ⟨hx,on⟩

private theorem rayZero {k : Type} [Field k] {f : ℕ} (M : NormalForms k 4 f) (U : Submodule k (Vec k 4))
    {p : Vec k 4} (inRay : p∈externalRays M U) : M.mapValue p=0 := by
  obtain ⟨q,h⟩ := Set.mem_iUnion.mp inRay
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp (q.val.submodule_eq ▸ h)
  rw [M.quadraticValue_scale,show M.mapValue q.val.rep=0 from q.property.1,smul_zero]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

/-- In ambient dimension f+4 every numerical row (β,j) of the complete
original nonopposite transform satisfies 6β−j ≤ 5(f+4)−16. The constants
are fixed before the field, coefficients, mask and original character. -/
theorem originalNonoppositeFixedRows_of_small (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (supportRows : Claim.fourNormalRows)
    (f a : ℕ) (four : 4≤f) (six : f≤6) :
    let n := f+4
    ∃ (b p₀ : ℕ) (C : ℝ),0<C ∧ (finiteSupportTable (originalRow f)).length≤b ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (E : Endpoint k n f 4) (ind : LinearIndependent (Alg k) E.H),let M := endpointNormalForms E ind
      M.genericallyFinite → (∀ y≠0,affineDim (M.fiber y)≤1) → ∀ U : Submodule (Alg k) (Vec (Alg k) 4),finrank (Alg k) U=2 → linearPoints U⊆M.base →
      (M.base \ linearPoints U).Finite → (M.base \ linearPoints U).Nonempty → (∀ x∈E.normalOpen,x∉U) →
      complexity E.openSet a → complexity E.normalOpen a → algebraicSet E.openSetᶜ →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → DimensionGrowth.rows (fun y : Vec k (n+n) ↦ E.original ψ (front y) (back y) true)
        (finiteSupportTable (originalRow f)) b C := by
  intro n
  let H := base.withGeometricRanks ι
  obtain ⟨b,p,layers⟩ := originalSupports_bounded_of_small H fourier (geometricRanks_fibre base ι) supportRows n f a four
  obtain ⟨r,C,pos,count⟩ := orth a
  refine ⟨(n+n)+Fintype.card (Fin 8)*((n+n)+b)+Fintype.card (Fin 8),max 2 (max p r),C,pos,by simp [finiteSupportTable],?_⟩
  intro k _ _ high E ind M gen levels U two line fin pts off cx normal closed ψ nt
  let K := Alg k
  let j := algebraMap k K
  have odd : ringChar k≠2 := by omega
  let _ : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero j).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨Q,sur,read⟩ := normalPair_parameterProjection E.frame
  let L := normalPair_twistFrame E.frame
  let S := originalSupports H M E ψ Q
  have estimate := layers k (by omega) M E gen levels U two line fin pts off cx normal ψ nt Q sur
  apply rows_of_finiteSupports (b:=b) (originalRow f) S _ C _
    (fun i ↦ (estimate i).1) (fun i ↦ (estimate i).2)
  · intro y
    let h := front (n:=n) y
    let l := back (m:=n) y
    let u := E.frame (extendVec j h)
    let v := normalCovector E.frame (extendVec j l)
    let z := Fin.append u.2 v
    let w := Fin.append u.1 (tangentCovector E.frame (extendVec j l))
    let D := pairedDomain M E.normalOpen u.2 v
    let T := retained E.normalOpen u.2 (twoEndpointFiber M u.2 v)
    let P := E.reduced h l true
    let G := retainedPhase M E z w
    have dom : P.domain 0=D := reducedDomain E ind h l
    have qeq : Q (extendVec j y)=z := read _
    have leq : L (extendVec j y)=Fin.append z w := normalPair_twistFrame_apply E.frame _
    have hd : front (n:=f) z=u.2 := funext (Fin.append_left _ _)
    have tl : back (m:=4) z=v := funext (Fin.append_right _ _)
    have exceed {d : ℕ} (gt : ¬dimAtMost D d) : extendVec j y∈Q ⁻¹' largerPairs M E.normalOpen d := by
      change Q (extendVec j y)∈largerPairs M E.normalOpen d
      rw [qeq]
      change ¬dimAtMost (pairedDomain M E.normalOpen (front z) (back z)) d
      rwa [hd,tl]
    have support {d i : ℕ} (ed : affineDim T=d) (live : H.rank G ψ 0 i≠0) :
        extendVec j y∈L ⁻¹' geometricDegreeSupport H M E ψ d i := by
      change L (extendVec j y)∈geometricDegreeSupport H M E ψ d i
      rw [leq]
      simp only [geometricDegreeSupport,joint,Set.mem_ofPred_eq,Fin.append_left,Fin.append_right,hd,tl]
      exact ⟨ed,live⟩
    have cap : dimAtMost D 4 := (fourfoldGeometry_of_small M levels U two line fin E.normalOpen off).1 _ _
    have sub : T⊆D := fun _ t ↦ ⟨⟨t.1.1,t.1.2.2.2⟩,t.2⟩
    have bd := endpointBoundaryDimension M U fin E.normalOpen off u.2 v
    have cut {d : ℕ} (small : dimAtMost D d) (i : ℕ) (hi : 2*d < i) : H.rank P ψ 0 i=0 :=
      E.geometricRanks_reduced_above_dimension h l true ⟨a,cx⟩ base odd ι ψ (dom.symm ▸ small) hi
    have amp (b : Fin 8) (cutoff : ∀ i>originalCut b,H.rank P ψ 0 i=0) :
        ‖E.original ψ h l true‖≤C*residueSize k^(originalRow f b).1 :=
      count k (by omega) n f 4 E cx.1 cx closed ψ h l true _ nt cutoff
    have onOpen (i : ℕ) (degree : 7 ≤ i ∨ (5 ≤ i ∧ ¬(u.2∈externalRays M U ∧ v=0))) (live : H.rank P ψ 0 i≠0) :
        H.rank G ψ 0 i≠0 := fun zero ↦ live (Nat.eq_zero_of_le_zero
          ((originalRank_le_nonzeroEndpoints base ι E ind odd ⟨a,cx⟩ U fin off ψ h l i degree).trans_eq zero))
    by_cases three : dimAtMost D 3
    · by_cases small : dimAtMost D 2
      · by_cases one : dimAtMost D 1
        · exact ⟨0,Set.mem_univ _,amp 0 (cut one)⟩
        exact ⟨1,exceed one,amp 1 (cut small)⟩
      by_cases zero : u.2∈externalRays M U ∧ v=0
      · refine ⟨3,?_,amp 3 (cut three)⟩
        change Q (extendVec j y)∈endpointZeroParameters M
        rw [qeq]
        change M.mapValue (front z)=0 ∧ back z=0
        rw [hd,tl]
        exact ⟨rayZero M U zero.1,zero.2⟩
      by_cases sixLive : H.rank P ψ 0 6=0
      · refine ⟨2,exceed small,amp 2 fun i hi ↦ ?_⟩
        change 5 < i at hi
        by_cases late : 6 < i
        · exact cut three i late
        exact (show i=6 by omega) ▸ sixLive
      exact ⟨4,support (retainedDimension sub three small (bd.2 zero)) (onOpen 6 (Or.inr ⟨by decide,zero⟩) sixLive),amp 4 (cut three)⟩
    have top := retainedDimension sub cap three bd.1
    by_cases eight : H.rank P ψ 0 8=0
    · by_cases seven : H.rank P ψ 0 7=0
      · refine ⟨5,exceed three,amp 5 fun i hi ↦ ?_⟩
        change 6 < i at hi
        by_cases late : 8 < i
        · exact cut cap i late
        rcases (show i=7 ∨ i=8 by omega) with rfl|rfl <;> assumption
      refine ⟨6,support top (onOpen 7 (Or.inl le_rfl) seven),amp 6 fun i hi ↦ ?_⟩
      change 7 < i at hi
      by_cases late : 8 < i
      · exact cut cap i late
      exact (show i=8 by omega) ▸ eight
    exact ⟨7,support top (onOpen 8 (Or.inl (by decide)) eight),amp 7 (cut cap)⟩
  intro i
  fin_cases i <;> simp [originalRow,n] <;> omega

/-- The Segre fibre calculation supplies the fixed original table at five or six outputs. -/
theorem originalNonoppositeFixedRows (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (supportRows : Claim.fourNormalRows)
    (f a : ℕ) (five : 5≤f) (six : f≤6) :
    let n := f+4
    ∃ (b p₀ : ℕ) (C : ℝ),0<C ∧ (finiteSupportTable (originalRow f)).length≤b ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (E : Endpoint k n f 4) (ind : LinearIndependent (Alg k) E.H),let M := endpointNormalForms E ind
      M.genericallyFinite → ∀ U : Submodule (Alg k) (Vec (Alg k) 4),finrank (Alg k) U=2 → linearPoints U⊆M.base →
      (M.base \ linearPoints U).Finite → (M.base \ linearPoints U).Nonempty → (∀ x∈E.normalOpen,x∉U) →
      complexity E.openSet a → complexity E.normalOpen a → algebraicSet E.openSetᶜ →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → DimensionGrowth.rows (fun y : Vec k (n+n) ↦ E.original ψ (front y) (back y) true)
        (finiteSupportTable (originalRow f)) b C := by
  intro n
  obtain ⟨b,p,C,pos,len,est⟩ := originalNonoppositeFixedRows_of_small base ι orth fourier supportRows f a (by omega) six
  refine ⟨b,max 2 p,C,pos,len,?_⟩
  intro k _ _ high E ind M gen U two line fin pts
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero (by omega : ringChar k≠2))⟩
  exact est k (by omega) E ind gen (smallFibres M five ⟨U,two,line,fin,pts⟩) U two line fin pts

/-- Each row of the complete nonopposite transform satisfies the fifth-scale budget. -/
theorem originalNonoppositeRows (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (rows : Claim.fourNormalRows)
    (f a : ℕ) (five : 5≤f) (six : f≤6) :
    let n := f+4
    ∃ (b p₀ : ℕ) (C : ℝ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (E : Endpoint k n f 4) (ind : LinearIndependent (Alg k) E.H),let M := endpointNormalForms E ind
      M.genericallyFinite → ∀ U : Submodule (Alg k) (Vec (Alg k) 4),finrank (Alg k) U=2 → linearPoints U⊆M.base →
      (M.base \ linearPoints U).Finite → (M.base \ linearPoints U).Nonempty → (∀ x∈E.normalOpen,x∉U) →
      complexity E.openSet a → complexity E.normalOpen a → algebraicSet E.openSetᶜ →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun y : Vec k (n+n) ↦ E.original ψ (front y) (back y) true) C b := by
  intro n
  obtain ⟨b,p,C,pos,len,estimate⟩ := originalNonoppositeFixedRows base ι orth fourier rows f a five six
  refine ⟨b,p,C,pos,?_⟩
  intro k _ _ high E ind M gen U two line fin pts off cx normal closed ψ nt
  refine ⟨_,len,?_,estimate k high E ind gen U two line fin pts off cx normal closed ψ nt⟩
  intro a ha
  obtain ⟨i,rfl⟩ := (finiteSupportTable_mem _ _).mp ha
  exact originalRow_fifth f five six i

end DimensionGrowth.LinePoint
