/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineRationalFrames
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseNonoppositeRows
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointPairTrace
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseNonoppositeRows

/-! The masked two-endpoint trace on all fibres of dimension at most three
in the base-line case. The size and codimension of every support are measured
simultaneously on the displacement and frequency parameters. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

def baseLineRegularRow : Fin 4 → ℝ × ℕ := ![(5,0),(6,2),(13/2,5),(7,8)]

def baseLineRegularTable := finiteSupportTable baseLineRegularRow

theorem baseLineRegularTable_fifth : ∀ a∈baseLineRegularTable,6*a.1-a.2≤34 := by
  intro a ha
  obtain ⟨i,rfl⟩ := (finiteSupportTable_mem baseLineRegularRow a).mp ha
  fin_cases i <;> norm_num [baseLineRegularRow]

def baseLineSmallEndpoint {k : Type} [Field k] (M : NormalForms (Alg k) 4 6) (z : Vec k (4+6)) : Prop :=
  let φ := algebraMap k (Alg k)
  dimAtMost (twoEndpointFiber M (extendVec φ (front z)) (extendVec φ (back z))) 3

private theorem baseLineThreeEndpoint_codim {k : Type} [Field k] [IsAlgClosed k] (M : NormalForms k 4 6)
    (inf : M.base.Infinite) (gen : M.genericallyFinite) : codimAtLeast (twoEndpointStratum M 3) 5 := by
  have cap := quaternaryEndpoints_threeDimensional_codim M gen (fun y ny ↦
    affineDim_le_of_dimAtMost (sixQuaternary_infiniteBase_nonzeroFibre M inf y ny))
  have sub : twoEndpointStratum M 3⊆{z : Vec k (4+6) | affineDim (twoEndpointFiber M (front z) (back z))=3} :=
    fun _ hz ↦ hz.2
  rcases cap with empty | ⟨size,d⟩
  · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ sub))
  exact Or.inr ⟨size,(affineDim_mono sub).trans d⟩

/-- At every parameter with fibre dimension at most three the four rows
hold for the trace on the two actual endpoint opens. The function being
bounded is extended by zero on the higher-dimensional fibres. -/
theorem baseLine_regularTraceRows (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists) :
    ∃ (C : ℝ) (b p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (H : NormalForms k 4 6) (M : NormalForms (Alg k) 4 6), M.base.Infinite → M.genericallyFinite →
      (∀ i,M.outputs i=geometric (H.outputs i)) → ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ D : Vec k (10+10) → ℂ,
      (∀ u,¬baseLineSmallEndpoint M (front u) → D u=0) →
      (∀ u,baseLineSmallEndpoint M (front u) → ‖D u‖≤residueSize k^4*‖twoEndpointTrace H M ψ (front u) (back u)‖) →
      rows D baseLineRegularTable b C := by
  obtain ⟨d,p,T,tp,twist⟩ := twoEndpoint_topTwists endpoint top 4 6
  obtain ⟨a,family⟩ := twoEndpointFamily_complexity 4 6
  obtain ⟨A,count⟩ := finiteFieldConstructible_count a (4+2)
  obtain ⟨d₂,c₂⟩ := twoEndpointStratum_complexity 4 6 2
  obtain ⟨d₃,c₃⟩ := twoEndpointStratum_complexity 4 6 3
  obtain ⟨d₈,c₈⟩ := finiteBaseTwistExceptional_support_of_codim d
  let B := 21+d₂+d₃+d₈
  let C := max A T
  have pos : 0<C := tp.trans_le (le_max_right ..)
  refine ⟨C,20+Fintype.card (Fin 4)*(20+B)+Fintype.card (Fin 4),p,pos,?_⟩
  intro k _ _ high H M inf gen defn ψ nt D outside estimate
  let K := Alg k
  let φ := algebraMap k K
  let L := LinearMap.funLeft K K (Fin.castAdd 10 : Fin 10 → Fin 20)
  have onto : Function.Surjective L := fun v ↦ ⟨Fin.append v (0:Vec K 10),funext (Fin.append_left v _)⟩
  obtain ⟨E,ce,de,weight⟩ := twist k high H M defn ψ nt 3 (by decide)
  have cod₃ := baseLineThreeEndpoint_codim M inf gen
  obtain ⟨cx₈,cod₈⟩ := c₈ K M E cod₃ ce de
  let S₂ := twoEndpointStratum M 2
  let S₃ := twoEndpointStratum M 3
  have cod₂ : codimAtLeast S₂ 2 := Or.inr ⟨by decide,affineDim_le_of_dimAtMost (dimAtMost_subset
    (S:=S₂) (fun z hz ↦ (show affineDim (twoEndpointFiber M (front z) (back z))=2 from hz.2).ge)
    (quaternaryEndpoints_largeFibres_dimension M))⟩
  let U : Fin 4 → Set (Vec K 20) := ![Set.univ,L ⁻¹' S₂,L ⁻¹' S₃,finiteBaseTwistExceptional M E]
  apply rows_of_finiteSupports (b:=B) baseLineRegularRow U D C (fun i ↦ by fin_cases i <;> decide)
  · intro i
    fin_cases i
    · let all : Chart K 20 := ⟨[],[]⟩
      exact ⟨by dsimp [B];omega,[all],by simp [B];omega,by simp [all,Chart.bounded],by simp [U,all,Chart.carrier]⟩
    · exact (complexity_linearPullback L (c₂ K M)).enlarge (by dsimp [B];omega)
    · exact (complexity_linearPullback L (c₃ K M)).enlarge (by dsimp [B];omega)
    · exact cx₈.enlarge (by dsimp [B];omega)
  · intro i
    fin_cases i
    · exact Or.inr ⟨by decide,by simp [U,baseLineRegularRow,affineDim_univ]⟩
    · exact codimAtLeast_surjectivePreimage L onto cod₂
    · exact codimAtLeast_surjectivePreimage L onto cod₃
    · exact cod₈
  · intro u
    let z : Vec k (4+6) := front u
    let w : Vec k (6+4) := back u
    let y := extendVec φ z
    let X := twoEndpointFiber M (front y) (back y)
    let V := ‖twoEndpointTrace H M ψ z w‖
    let q := residueSize k
    have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
    change ∃ i,extendVec φ u∈U i ∧ ‖D u‖≤C*q^(baseLineRegularRow i).1
    by_cases small : baseLineSmallEndpoint M z
    swap
    · refine ⟨0,Set.mem_univ _,?_⟩
      rw [outside u small,norm_zero]
      exact mul_nonneg pos.le (Real.rpow_nonneg qp.le _)
    have amp {j : ℝ} (bound : V≤C*q^j) : ‖D u‖≤C*q^(4+j) := by
      calc
        ‖D u‖ ≤ q^4*V := estimate u small
        _ ≤ q^4*(C*q^j) := mul_le_mul_of_nonneg_left bound (pow_nonneg qp.le _)
        _ = C*q^(4+j) := by rw [Real.rpow_add qp];norm_num;ring
    have cx : complexity X a := by
      simpa only [endpointFamily_fibre] using (family K M).fibre y
    have num (j : ℕ) (cap : dimAtMost X j) : ‖D u‖≤C*q^(4+(j:ℝ)) := by
      apply amp
      rw [Real.rpow_natCast]
      exact (endpointPhaseSum_le_card ψ _ _).trans (((count k X j cx cap).2).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg qp.le _)))
    by_cases one : dimAtMost X 1
    · exact ⟨0,Set.mem_univ _,by have h := num 1 one; norm_num [baseLineRegularRow] at h ⊢; exact h⟩
    by_cases two : dimAtMost X 2
    · refine ⟨1,?_,by have h := num 2 two; norm_num [baseLineRegularRow] at h ⊢; exact h⟩
      exact attainedDimension (j:=1) two one
    obtain ⟨nonempty,hd⟩ := attainedDimension (j:=2) (show dimAtMost X 3 from small) two
    have stratum : y∈S₃ := ⟨nonempty,hd⟩
    by_cases special : geomGrid (E y) w
    · exact ⟨3,⟨special,stratum⟩,by have h := num 3 small; norm_num [baseLineRegularRow] at h ⊢; exact h⟩
    refine ⟨2,stratum,?_⟩
    have cut := (weight z w hd).2 special
    have h := amp (cut.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg qp.le _)))
    norm_num [baseLineRegularRow] at h ⊢
    exact h

theorem sixQuaternary_infiniteBase_zeroFibre_dimension {k : Type} [Field k] [IsAlgClosed k]
    (M : NormalForms k 4 6) (inf : M.base.Infinite) : dimAtMost (M.fiber 0) 2 := by
  obtain ⟨T,A,N,one,output,values,_⟩ := sixQuaternary_infiniteBase_adapted M inf
  have maps (x : Vec k 4) (hx : x∈M.fiber 0) : T.symm x∈N.fiber 0 := by
    change N.mapValue (T.symm x)=0
    rw [values,T.apply_symm_apply]
    exact hx
  apply dimAtMost_of_affineDim_le (d:=2) (M.fiber 0)
  exact (linearImage_dimension_le (N.fiber 0) (M.fiber 0) T.symm.toLinearMap T.toLinearMap maps
    (fun x _ ↦ T.apply_symm_apply x)).trans (affineDim_le_of_dimAtMost (baseLineQuotient_zeroFibre_dimension N A one output))

/-- On the original ten coordinates the mask is fixed before the character
and has a complement of codimension two. On every small fibre the rows are
for the actual masked nonopposite sum of the cubic. -/
theorem sixQuaternary_baseLine_regularRows (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists) :
    ∃ (C : ℝ) (b p : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p<ringChar k →
      ∀ (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (H : NormalForms k 4 6)
        (M : NormalForms (Alg k) 4 6), M.base.Infinite → M.genericallyFinite →
        (∀ i,M.outputs i=geometric (H.outputs i)) →
        (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
        ∃ Z : Set (Vec (Alg k) 10),complexity Z 21 ∧ codimAtLeast Z 2 ∧
          {x : Vec k 10 | ¬geomGrid Z x}={x | H.mapValue (e x).2≠0} ∧ ∀ ψ : AddChar k ℂ,ψ≠1 →
          rows (fun s : Vec k (10+10) ↦ if front s=0 ∨ ¬baseLineSmallEndpoint M
              (Fin.append (e (front s)).2 (normalCovector e (back s))) then 0 else
            scalarPiece ψ F {x | ¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front s) (back s))
            baseLineRegularTable b C := by
  obtain ⟨C,b,p,cp,regular⟩ := baseLine_regularTraceRows endpoint top
  refine ⟨C,20+b,p,cp,?_⟩
  intro k _ _ high F e H M inf gen defn form
  have cod : codimAtLeast {x : Vec (Alg k) 4 | M.mapValue x=0} 2 :=
    Or.inr ⟨by decide,affineDim_le_of_dimAtMost (sixQuaternary_infiniteBase_zeroFibre_dimension M inf)⟩
  obtain ⟨Z,cz,dz,mask⟩ := normalOutput_deletedLocus e H M defn cod
  refine ⟨Z,cz,dz,mask,fun ψ nt ↦ ?_⟩
  let q := Fintype.card k
  let D (u : Vec k (10+10)) := if baseLineSmallEndpoint M (front u) then
    (q:ℂ)^4*twoEndpointTrace H M ψ (front u) (back u) else 0
  have normD (u) (small : baseLineSmallEndpoint M (front u)) :
      ‖D u‖=residueSize k^4*‖twoEndpointTrace H M ψ (front u) (back u)‖ := by
    simp only [D,small,ite_true,norm_mul,norm_pow,Complex.norm_natCast,q,residueSize]
  have rowsD := regular k high H M inf gen defn ψ nt D (fun u hu ↦ by simp [D,hu])
    (fun u hu ↦ (normD u hu).le)
  let L := normalPair_twistFrame e
  apply rows_linearPullback_of_norm_le L.toLinearMap L.surjective rowsD
  intro u
  let z := Fin.append (e (front u)).2 (normalCovector e (back u))
  let w := Fin.append (e (front u)).1 (tangentCovector e (back u))
  by_cases outside : front u=0 ∨ ¬baseLineSmallEndpoint M z
  · exact (show ‖(if front u=0 ∨ ¬baseLineSmallEndpoint M z then 0 else _)‖ ≤ ‖D (L u)‖ from by
      rw [ite_eq_left outside,norm_zero];exact norm_nonneg _)
  rw [ite_eq_right outside,mask,maskedEndpointPair_trace F e H M defn form ψ nt]
  have pair : L.toLinearMap u=Fin.append z w := normalPair_twistFrame_apply e u
  have frontEq : front (Fin.append z w)=z := funext (Fin.append_left z w)
  have backEq : back (Fin.append z w)=w := funext (Fin.append_right z w)
  have small : baseLineSmallEndpoint M (front (Fin.append z w)) := by
    rw [frontEq]
    exact Classical.byContradiction fun off ↦ outside (Or.inr off)
  rw [pair,normD _ small,frontEq,backEq,norm_mul,norm_mul,norm_pow,norm_inv,norm_pow,Complex.norm_natCast]
  change (q:ℝ)⁻¹^2*q^6*‖twoEndpointTrace H M ψ z w‖≤(q:ℝ)^4*‖twoEndpointTrace H M ψ z w‖
  have qp : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact le_of_eq (congrArg (·*‖twoEndpointTrace H M ψ z w‖) (by field_simp : (q:ℝ)⁻¹^2*q^6=(q:ℝ)^4))

/-- When the geometric projective base consists of a single line these
four rows cover the entire nonopposite term in the original coordinates. -/
theorem sixQuaternary_singleLine_nonoppositeRows (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists) :
    ∃ (C : ℝ) (b p : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p<ringChar k →
      ∀ (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (H : NormalForms k 4 6)
        (M : NormalForms (Alg k) 4 6),M.base.Infinite → M.genericallyFinite → singleLine M.base →
        (∀ i,M.outputs i=geometric (H.outputs i)) →
        (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
        ∃ Z : Set (Vec (Alg k) 10),complexity Z 21 ∧ codimAtLeast Z 2 ∧ ∀ ψ : AddChar k ℂ,ψ≠1 →
          rows (fun s : Vec k (10+10) ↦ if front s=0 then 0 else
            scalarPiece ψ F {x | ¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front s) (back s))
            baseLineRegularTable b C := by
  obtain ⟨C,b,p,pos,regular⟩ := sixQuaternary_baseLine_regularRows endpoint top
  refine ⟨C,b,p,pos,?_⟩
  intro k _ _ high F e H M inf gen line defn form
  obtain ⟨Z,cx,cod,_,rowsZ⟩ := regular k high F e H M inf gen defn form
  have small (z : Vec k (4+6)) : baseLineSmallEndpoint M z :=
    (quaternaryEndpoints_singleLine M line (fun y ny ↦ affineDim_le_of_dimAtMost
      (sixQuaternary_infiniteBase_nonzeroFibre M inf y ny)) _ _).1
  exact ⟨Z,cx,cod,fun ψ nt ↦ by simpa only [small,not_true_eq_false,or_false] using rowsZ ψ nt⟩

end DimensionGrowth
