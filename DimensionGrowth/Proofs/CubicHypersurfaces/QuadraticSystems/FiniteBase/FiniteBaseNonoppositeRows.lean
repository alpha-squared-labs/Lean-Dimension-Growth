/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! The nonopposite-scalar rows on the twenty original variables of the endpoint incidence
estimates for quadratic outputs. The two-zero endpoints are kept, with a separate row of
codimension nine and full amplitude. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

private def finiteBaseNonoppositeRow : Fin 5 → ℝ × ℕ := ![(5,0),(6,2),(13/2,5),(7,8),(7,9)]

def finiteBaseNonoppositeTable : List (ℝ × ℕ) := finiteSupportTable finiteBaseNonoppositeRow

theorem finiteBaseNonoppositeTable_fifth : ∀ a∈finiteBaseNonoppositeTable,6*a.1-a.2≤34 := by
  intro a mem
  obtain ⟨i,rfl⟩ := (finiteSupportTable_mem finiteBaseNonoppositeRow a).mp mem
  fin_cases i <;> norm_num [finiteBaseNonoppositeRow]

private theorem attainedDimension {K : Type} [Field K] {n j : ℕ} {S : Set (Vec K n)}
    (hi : dimAtMost S ((j+1 : ℕ):ℤ)) (lo : ¬dimAtMost S (j:ℤ)) :
    S.Nonempty ∧ affineDim S=(j+1:ℕ) := by
  rcases hi with empty | ⟨d,h,le⟩
  · exact (lo (Or.inl empty)).elim
  have eq : d=j+1 := by
    by_contra ne
    exact lo (Or.inr ⟨d,h,by omega⟩)
  exact ⟨Set.ne_empty_iff_nonempty.mp (fun e ↦ lo (Or.inl e)),eq ▸ h⟩

/-- Every nonopposite term in a split rational presentation of the
finite-base six-output model, including fibres with vanishing endpoint
values. `Claim.topDegreeTwists` acts on the actual residual phase in the field of summation. -/
theorem finiteBaseSix_nonoppositeRows_of_codim (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists) :
    ∃ (C : ℝ) (b p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
        (H : NormalForms k 4 6) (M : NormalForms (Alg k) 4 6), M.base.Finite → codimAtLeast (twoEndpointStratum M 3) 5 →
        (∀ i,M.outputs i=geometric (H.outputs i)) →
        (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
        ∀ (ψ : AddChar k ℂ), ψ≠1 → rows (fun s : Vec k (10+10) ↦
          scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0) (front s) (back s)) finiteBaseNonoppositeTable b C := by
  obtain ⟨A,_,count⟩ := normalPair_dimension_bound 4 6 (by decide)
  obtain ⟨R,rp,remainder⟩ := finiteBase_pair_boundOfTrace
  obtain ⟨d,p₀,T,tp,topBound⟩ := twoEndpoint_topTwists endpoint top 4 6
  obtain ⟨d₂,two⟩ := fullEndpointStratum_complexity 6 2
  obtain ⟨d₃,three⟩ := twoEndpointStratum_complexity 4 6 3
  obtain ⟨d₈,exception⟩ := finiteBaseTwistExceptional_support_of_codim d
  obtain ⟨d₉,zeros⟩ := endpointZeroParameters_complexity 4 6
  let C := max A (T+R)
  let B := 21+d₂+d₃+d₈+d₉
  refine ⟨C,20+Fintype.card (Fin 5)*(20+B)+Fintype.card (Fin 5),p₀,
    (add_pos tp rp).trans_le (le_max_right ..),?_⟩
  intro k _ _ high F e H M base cod₃ defn form ψ nt
  let K := Alg k
  let φ := algebraMap k K
  let L := normalPair_twistFrame e
  let P := (L.toLinearMap.toMatrix'.map φ).mulVecLin
  have surP : Function.Surjective P := geometricQuotient_surjective L.toLinearMap L.surjective
  obtain ⟨N,onto,read⟩ := normalPair_parameterProjection e
  let Q := (N.toMatrix'.map φ).mulVecLin
  have surQ : Function.Surjective Q := geometricQuotient_surjective N onto
  obtain ⟨E,cxE,codE,profile⟩ := topBound k high H M defn ψ nt 3 (by decide)
  obtain ⟨cx₈,cod₈⟩ := exception K M E cod₃ cxE codE
  let S₂ := fullEndpointStratum M 2
  let S₃ := twoEndpointStratum M 3
  have cod₂ : codimAtLeast S₂ 2 := Or.inr ⟨by decide,affineDim_le_of_dimAtMost (dimAtMost_subset
    (S:=S₂) (fun z hz ↦ (show affineDim (fullEndpointFiber M (front z) (back z))=2 from hz.2).ge)
    (quaternaryFullEndpoints_largeFibres_dimension M))⟩
  let U : Fin 5 → Set (Vec K 20) := ![Set.univ,Q ⁻¹' S₂,Q ⁻¹' S₃,
    P ⁻¹' finiteBaseTwistExceptional M E,Q ⁻¹' endpointZeroParameters M]
  apply rows_of_finiteSupports (b:=B) finiteBaseNonoppositeRow U _ C (fun i ↦ by fin_cases i <;> decide)
  · intro i
    fin_cases i
    · let whole : Chart K 20 := ⟨[],[]⟩
      exact ⟨by dsimp [B]; omega,[whole],by simp [B];omega,by simp [whole,Chart.bounded],by simp [U,whole,Chart.carrier]⟩
    · exact (complexity_linearPullback Q (two K M)).enlarge (by dsimp [B]; omega)
    · exact (complexity_linearPullback Q (three K M)).enlarge (by dsimp [B]; omega)
    · exact (complexity_linearPullback P cx₈).enlarge (by dsimp [B]; omega)
    · exact (complexity_linearPullback Q (zeros K M)).enlarge (by dsimp [B]; omega)
  · intro i
    fin_cases i
    · exact Or.inr ⟨by decide,by simp [U,finiteBaseNonoppositeRow,affineDim_univ]⟩
    · exact codimAtLeast_surjectivePreimage Q surQ cod₂
    · exact codimAtLeast_surjectivePreimage Q surQ cod₃
    · exact codimAtLeast_surjectivePreimage P surP cod₈
    · exact codimAtLeast_surjectivePreimage Q surQ (endpointZeroParameters_codim M base)
  · intro s
    let h : Vec k 10 := front s
    let l : Vec k 10 := back s
    let z := Fin.append (e h).2 (normalCovector e l)
    let w := Fin.append (e h).1 (tangentCovector e l)
    let z' := extendVec φ z
    let w' := extendVec φ w
    let p := extendVec φ (e h).2
    let v := extendVec φ (normalCovector e l)
    have extPair {a b : ℕ} (x : Vec k a) (y : Vec k b) : extendVec φ (Fin.append x y)=Fin.append (extendVec φ x) (extendVec φ y) := by
      funext i
      cases i using Fin.addCases <;> simp [extendVec]
    have pv : z'=Fin.append p v := extPair _ _
    have hpv : front (n:=6) z'=p := pv ▸ (funext (Fin.append_left p v))
    have vpv : back (m:=4) z'=v := pv ▸ (funext (Fin.append_right p v))
    have qz : Q (extendVec φ s)=z' := (geometricQuotient_extendVec N s).trans (congrArg (extendVec φ) (read s))
    have pz : P (extendVec φ s)=Fin.append z' w' := (geometricQuotient_extendVec L.toLinearMap s).trans
      ((congrArg (extendVec φ) (normalPair_twistFrame_apply e s)).trans (extPair z w))
    let S := fullEndpointFiber M p v
    let q := residueSize k
    let D := ‖scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0) h l‖
    have output (x) : extendVec φ (H.mapValue x)=M.mapValue (extendVec φ x) := by
      funext i
      change φ (eval x (H.outputs i))=eval _ (M.outputs i)
      rw [defn]; exact MvPolynomial.map_eval φ x (H.outputs i)
    have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
    have qo : 1≤q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α:=k)))
    have num (j : ℕ) (cap : dimAtMost S j) : D≤C*q^(4+j) :=
      (count k 10 F e M H.mapValue (fun x ↦ eval x H.residual) output form ψ nt h l j cap).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg qp.le _))
    change ∃ i,extendVec φ s∈U i ∧ D≤C*q^(finiteBaseNonoppositeRow i).1
    by_cases one : dimAtMost S 1
    · exact ⟨0,Set.mem_univ _,by simpa [finiteBaseNonoppositeRow] using num 1 one⟩
    by_cases two : dimAtMost S 2
    · have baseTwo := attainedDimension (j:=1) two one
      refine ⟨1,?_,by simpa [finiteBaseNonoppositeRow] using num 2 two⟩
      change (fullEndpointFiber M (front (Q (extendVec φ s))) (back (Q (extendVec φ s)))).Nonempty ∧ _
      rw [qz,hpv,vpv]
      exact baseTwo
    have full := finiteBase_fullEndpoint_dimension M base p v
    have fullThree := (attainedDimension (j:=2) full.1 two).2
    have cap₇ : D≤C*q^(7:ℕ) := num 3 full.1
    by_cases zero : geomGrid (endpointZeroParameters M) z
    · exact ⟨4,(show Q (extendVec φ s)∈endpointZeroParameters M from qz ▸ zero),
        by simpa [finiteBaseNonoppositeRow] using cap₇⟩
    have off : ¬(M.mapValue p=0 ∧ v=0) := by
      intro both
      apply zero
      change M.mapValue (front z')=0 ∧ back z'=0
      rwa [hpv,vpv]
    have hd := finiteBase_threeEndpoint_nonzero M base p v fullThree off
    have stratum : z'∈S₃ := by
      change (twoEndpointFiber M (front z') (back z')).Nonempty ∧ affineDim (twoEndpointFiber M (front z') (back z'))=3
      rw [hpv,vpv]
      refine ⟨Set.ne_empty_iff_nonempty.mp ?_,hd⟩
      intro empty
      rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at hd
      exact WithBot.bot_ne_coe hd
    by_cases special : geomGrid (E z') w
    · refine ⟨3,?_,by simpa [finiteBaseNonoppositeRow] using cap₇⟩
      change P (extendVec φ s)∈finiteBaseTwistExceptional M E
      rw [pz]
      change back (Fin.append z' w')∈E (front (Fin.append z' w')) ∧ front (Fin.append z' w')∈S₃
      rw [show front (Fin.append z' w')=z' from funext (Fin.append_left z' w'),
        show back (Fin.append z' w')=w' from funext (Fin.append_right z' w')]
      exact ⟨special,stratum⟩
    refine ⟨2,(show Q (extendVec φ s)∈S₃ from qz ▸ stratum),?_⟩
    change D≤C*q^(13/2:ℝ)
    have split := remainder k F e H M base defn form ψ nt h l zero
    have trace := (profile z w (by
      change affineDim (twoEndpointFiber M (front z') (back z'))=3
      rwa [hpv,vpv])).2 special
    have powCap : q^2≤q^((3:ℝ)-1/2) := by
      rw [←Real.rpow_natCast q 2]
      exact Real.rpow_le_rpow_of_exponent_le qo (by norm_num)
    have exponent : q^4*q^((3:ℝ)-1/2)=q^(13/2:ℝ) := by rw [←Real.rpow_natCast q 4,←Real.rpow_add qp];norm_num
    calc
      D ≤ q^4*(‖twoEndpointTrace H M ψ z w‖+R*q^2) := split
      _ ≤ q^4*(T*q^((3:ℝ)-1/2)+R*q^((3:ℝ)-1/2)) :=
        mul_le_mul_of_nonneg_left (add_le_add trace (mul_le_mul_of_nonneg_left powCap rp.le)) (pow_nonneg qp.le _)
      _ = (T+R)*q^(13/2:ℝ) := by rw [←exponent];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg qp.le _)

/-- The finite-base generically finite case of `Claim.finiteBaseSixOutputs`. -/
theorem finiteBaseSix_nonoppositeRows (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists) :
    ∃ (C : ℝ) (b p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
        (H : NormalForms k 4 6) (M : NormalForms (Alg k) 4 6), M.base.Finite → M.genericallyFinite →
        (∀ i,M.outputs i=geometric (H.outputs i)) →
        (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
        ∀ (ψ : AddChar k ℂ), ψ≠1 → rows (fun s : Vec k (10+10) ↦
          scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0) (front s) (back s)) finiteBaseNonoppositeTable b C := by
  obtain ⟨C,b,p₀,pos,apply⟩ := finiteBaseSix_nonoppositeRows_of_codim endpoint top
  exact ⟨C,b,p₀,pos,fun k _ _ high F e H M base gen ↦
    apply k high F e H M base (finiteBase_threeEndpoint_codim M base gen)⟩

end DimensionGrowth
