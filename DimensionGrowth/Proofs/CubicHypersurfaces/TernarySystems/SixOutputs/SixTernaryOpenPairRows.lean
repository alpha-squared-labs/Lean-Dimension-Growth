/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryOpenTopSupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryOpenFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryOpenSingle
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelFrameSingle
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelOpenStalk
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelResidueEndpoint
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointPairTrace
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseNonoppositeRows

/-! The four nonopposite rows for six ternary quadrics. Endpoint orthogonality on the open gives
the dimension bounds. On two-dimensional fibres `Claim.topDegreeTwists` gives a half-power saving
outside a codimension-two locus in the coefficient frequencies. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth
open EllipticArtinSchreier

@[expose] def sixTernaryOpenRow : Fin 4 → ℝ × ℕ := ![(4,0),(5,2),(11/2,5),(6,7)]
@[expose] def sixTernaryOpenTable := finiteSupportTable sixTernaryOpenRow

theorem sixTernary_openQuarter : ∀ a∈sixTernaryOpenTable, 5*a.1-a.2≤23 := by
  intro a ha
  obtain ⟨i,rfl⟩ := (finiteSupportTable_mem sixTernaryOpenRow _).mp ha
  fin_cases i <;> norm_num [sixTernaryOpenRow]

set_option maxHeartbeats 900000 in
theorem sixTernary_openRowsWithSingle (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : EndpointOrthogonality.OpenEndpointOrthogonality (base.withGeometricRanks ι))
    (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists) :
    ∃ (p b : ℕ) (C S : ℝ), 0<C ∧ 0<S ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)]
      (F : Poly k 9), p<ringChar k → F.IsHomogeneous 3 → geomNormal F 3 6 (fun _ ↦ True) →
      ∃ Z : Set (Vec (Alg k) 9), complexity Z 19 ∧ codimAtLeast Z 3 ∧
      ∀ (ψ : AddChar k ℂ), ψ≠1 →
      (∀ l, ‖singleFT ψ (centered F {x | ¬geomGrid Z x}) l‖≤S*residueSize k^6) ∧
      rows (fun y : Vec k (9+9) ↦
        scalarPiece ψ F {x | ¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front y) (back y)) sixTernaryOpenTable b C := by
  classical
  obtain ⟨d,p,T,tp,twists⟩ := twoEndpoint_topTwists endpoint top 3 6
  obtain ⟨sp,S,sp₀,single⟩ := sixTernary_openSingle base ι orth 17
  obtain ⟨r,c,cp,stalk⟩ := nonzeroOutput_pairBound_at_stalk base ι orth 17
  obtain ⟨d₁,first⟩ := twoEndpointStratum_complexity 3 6 1
  obtain ⟨d₂,second⟩ := twoEndpointStratum_complexity 3 6 2
  obtain ⟨d₃,exception⟩ := sixTernary_openTopSupport d
  let B := 19+d₁+d₂+d₃
  let C := max c T
  refine ⟨max sp (max 3 (max p r)),18+Fintype.card (Fin 4)*(18+B)+Fintype.card (Fin 4),C,S,cp.trans_le (le_max_left ..),sp₀,?_⟩
  intro k _ _ _ F high hom geom
  have pairGood : max 3 (max p r)<ringChar k := (le_max_right ..).trans_lt high
  have char : 3<ringChar k := (le_max_left ..).trans_lt pairGood
  have large : max p r<ringChar k := (le_max_right ..).trans_lt pairGood
  obtain ⟨e,H,M,defined,form⟩ := sixTernary_openPolynomialFrame F hom geom
  obtain ⟨E,ef,frame,forms,residual,mask,cx,op,original⟩ := nonzeroOutput_endpointOfFrame (f:=6) (t:=3) char e F hom H M defined form
  have baseCod : codimAtLeast {x | M.mapValue x=0} 3 := by
    have eq : {x | M.mapValue x=0}=({0}:Set (Vec (Alg k) 3)) := Set.ext fun x ↦ sixTernary_mapValue_zero M x
    exact Or.inr ⟨by decide,eq ▸ affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton _))⟩
  obtain ⟨Z,cz,cd,grid⟩ := normalOutput_deletedLocus e H M defined baseCod
  refine ⟨Z,cz,cd,?_⟩
  intro ψ nt
  constructor
  · intro l
    have bd := single k ((le_max_left ..).trans_lt high) E M forms mask cx op ψ nt l
    rwa [nonzeroOutput_single_grid e H M defined E frame mask ψ nt l,ef,←grid] at bd
  obtain ⟨V,vs,vd,save⟩ := twists k ((le_max_left ..).trans_lt large) H M defined ψ nt 2 (by decide)
  let K := Alg k
  let φ := algebraMap k K
  let L := normalPair_twistFrame E.frame
  let head := LinearMap.funLeft K K (Fin.castAdd 9 : Fin 9 → Fin (9+9))
  let P := head.comp L.toLinearMap
  have onto : Function.Surjective head := fun y ↦ ⟨Fin.append y (0:Vec K 9),funext (Fin.append_left y _)⟩
  let W := joint V ∩ (front (n:=9) ⁻¹' twoEndpointStratum M 2)
  obtain ⟨cw,dw⟩ := exception K M V vs vd
  let U : Fin 4 → Set (Vec K (9+9)) :=
    ![Set.univ,P ⁻¹' twoEndpointStratum M 1,P ⁻¹' twoEndpointStratum M 2,L ⁻¹' W]
  let G (y : Vec k (9+9)) := E.original ψ (front y) (back y) true
  rw [grid]
  simp_rw [←original ψ]
  apply rows_of_finiteSupports (b:=B) sixTernaryOpenRow U G C (fun i ↦ by fin_cases i <;> decide)
  · intro i
    fin_cases i
    · let A : Chart K 18 := ⟨[],[]⟩
      exact ⟨by dsimp [B];omega,[A],by simp [B];omega,by simp [A,Chart.bounded],by simp [U,A,Chart.carrier]⟩
    · exact (complexity_linearPullback P (first K M)).enlarge (by dsimp [B];omega)
    · exact (complexity_linearPullback P (second K M)).enlarge (by dsimp [B];omega)
    · exact (complexity_linearPullback L.toLinearMap cw).enlarge (by dsimp [B];omega)
  · intro i
    fin_cases i
    · exact Or.inr ⟨by decide,by simp [U,sixTernaryOpenRow,affineDim_univ]⟩
    · exact codimAtLeast_surjectivePreimage P (onto.comp L.surjective) (sixTernary_openStrata_codimension M).1
    · exact codimAtLeast_surjectivePreimage P (onto.comp L.surjective) (sixTernary_openStrata_codimension M).2
    · exact codimAtLeast_surjectivePreimage L.toLinearMap L.surjective dw
  · intro y
    let h : Vec k 9 := front y
    let l : Vec k 9 := back y
    let z := Fin.append (e h).2 (normalCovector e l)
    let w := Fin.append (e h).1 (tangentCovector e l)
    let y' := L (extendVec φ y)
    let z' := front (n:=9) y'
    let X := twoEndpointFiber M (front (n:=6) z') (back (m:=3) z')
    let q := residueSize k
    have ch : Fin.append (extendVec φ h) (extendVec φ l)=extendVec φ y := @Fin.append_castAdd_natAdd 9 9 K (extendVec φ y)
    have extp {a b : ℕ} (x : Vec k a) (v : Vec k b) : extendVec φ (Fin.append x v)=Fin.append (extendVec φ x) (extendVec φ v) := by
      funext i
      cases i using Fin.addCases <;> simp [extendVec,-Fin.natAdd_eq_addNat]
    have coord : y'=Fin.append (extendVec φ z) (extendVec φ w) := by
      change normalPair_twistFrame E.frame (extendVec φ y)=_
      rw [←ch,endpointFrameOver_twistFrame E e frame,normalPair_twistFrame_apply]
      simp only [show front (n:=9) (Fin.append h l)=h from funext (Fin.append_left _ _),
        show back (m:=9) (Fin.append h l)=l from funext (Fin.append_right _ _)]
      exact extp z w
    have headEq : z'=extendVec φ z := by
      change front (n:=9) y'=_
      rw [coord]
      exact funext (Fin.append_left _ _)
    have tailEq : back (m:=9) y'=extendVec φ w := coord ▸ funext (Fin.append_right _ _)
    have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
    have one : 1≤q := by change (1:ℝ)≤(Fintype.card k:ℝ); exact_mod_cast Fintype.card_pos (α:=k)
    have atDim (d' : ℕ) (cap : dimAtMost X d') : ‖G y‖≤C*q^(4+(d':ℝ)) := by
      have test := stalk k ((le_max_right ..).trans_lt large) 9 6 3 E H M forms defined residual mask cx op ψ nt h l d'
      dsimp only at test
      rw [ch] at test
      obtain ⟨i,le,_,bd⟩ := test cap
      have expo : (6:ℝ)-2+(i:ℝ)/2≤4+(d':ℝ) := by
        have le' : (i:ℝ)≤2*(d':ℝ) := by exact_mod_cast le
        linarith
      exact bd.trans (mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_le one expo) (Real.rpow_nonneg qp.le _) (le_max_left c T |>.trans' cp.le))
    by_cases zero : dimAtMost X 0
    · exact ⟨0,Set.mem_univ _,by simpa [sixTernaryOpenRow] using atDim 0 zero⟩
    by_cases low : dimAtMost X 1
    · refine ⟨1,attainedDimension (j:=0) low zero,?_⟩
      have h := atDim 1 low
      norm_num [sixTernaryOpenRow,q] at h ⊢
      exact h
    have cap : dimAtMost X 2 := fiveTernary_twoEndpoint_dimension M (by decide) _ _
    have two := attainedDimension (j:=1) cap low
    by_cases bad : geomGrid (V (extendVec φ z)) w
    · refine ⟨3,⟨?_,two⟩,?_⟩
      · change back (m:=9) y'∈V z'
        rwa [headEq,tailEq]
      · have h := atDim 2 cap
        norm_num [sixTernaryOpenRow,q] at h ⊢
        exact h
    refine ⟨2,two,?_⟩
    have dim : affineDim (twoEndpointFiber M (extendVec φ (front z)) (extendVec φ (back z)))=2 := by
      have eq := two.2
      change affineDim (twoEndpointFiber M (front (n:=6) z') (back (m:=3) z'))=2 at eq
      rwa [headEq] at eq
    have saved := (save z w dim).2 bad
    have normEq : ‖G y‖=q^4*‖twoEndpointTrace H M ψ z w‖ := by
      change ‖E.original ψ h l true‖=_
      rw [original,maskedEndpointPair_trace F e H M defined form ψ nt]
      simp only [norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
      change q⁻¹^2*q^6*_=q^4*_
      exact congrArg (·*‖twoEndpointTrace H M ψ z w‖) (by field_simp : q⁻¹^2*q^6=q^4)
    rw [normEq]
    calc
      _ ≤ q^4*(T*q^((2:ℝ)-1/2)) := mul_le_mul_of_nonneg_left saved (pow_nonneg qp.le _)
      _ = T*q^(11/2:ℝ) := by rw [show (11/2:ℝ)=4+(2-1/2) by norm_num,Real.rpow_add qp];norm_num;ring
      _ ≤ C*q^(sixTernaryOpenRow 2).1 := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg qp.le _)

theorem sixTernary_openPairRows (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : EndpointOrthogonality.OpenEndpointOrthogonality (base.withGeometricRanks ι))
    (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists) :
    ∃ (p b : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)]
      (F : Poly k 9), p<ringChar k → F.IsHomogeneous 3 → geomNormal F 3 6 (fun _ ↦ True) →
      ∃ Z : Set (Vec (Alg k) 9), complexity Z 19 ∧ codimAtLeast Z 3 ∧
      ∀ (ψ : AddChar k ℂ), ψ≠1 → rows (fun y : Vec k (9+9) ↦
        scalarPiece ψ F {x | ¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front y) (back y)) sixTernaryOpenTable b C := by
  obtain ⟨p,b,C,S,cp,_,both⟩ := sixTernary_openRowsWithSingle base ι orth endpoint top
  refine ⟨p,b,C,cp,?_⟩
  intro k _ _ _ F high hom geom
  obtain ⟨Z,cx,cod,use⟩ := both k F high hom geom
  exact ⟨Z,cx,cod,fun ψ nt ↦ (use ψ nt).2⟩

end DimensionGrowth
