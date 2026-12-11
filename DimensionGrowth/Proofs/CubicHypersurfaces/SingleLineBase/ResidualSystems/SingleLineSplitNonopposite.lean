/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointPairTrace
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLinePairedSupport
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseNonoppositeRows
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection

/-! The single-line count with small nonzero fibres in a rational normal frame. The same two endpoint
masks occur in the original transform and in the twist family of `Claim.topDegreeTwists`. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

def singleLinePairRow (f : ℕ) : Fin 4 → ℝ × ℕ :=
  ![((f:ℝ)-1,0),(f,f-4),((f:ℝ)+1/2,f-1),((f:ℝ)+1,f+2)]

theorem singleLinePairRow_fifth {f : ℕ} (lo : 4≤f) (hi : f≤10) :
    ∀ a∈finiteSupportTable (singleLinePairRow f),6*a.1-a.2≤5*(f:ℝ)+4 := by
  intro a ha
  obtain ⟨i,rfl⟩ := (finiteSupportTable_mem _ a).mp ha
  have cap : (f:ℝ)≤10 := by exact_mod_cast hi
  fin_cases i <;> simp [singleLinePairRow,Nat.cast_sub lo,Nat.cast_sub (by omega : 1≤f)] <;> linarith

/-- With the numerical twist `Claim.topDegreeTwists`, the half-power bound outside
the exceptional twists completes all four rows for the actual masked
nonopposite scalar sum. The original parameter grid is left intact. -/
theorem singleLine_splitNonoppositeRows (top : Claim.topDegreeTwists) (f : ℕ) (four : 4≤f) :
    ∃ (C : ℝ) (B p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k (f+4)) (e : Vec k (f+4) ≃ₗ[k] (Vec k f × Vec k 4)) (H : NormalForms k 4 f)
        (M : NormalForms (Alg k) 4 f),singleLine M.base → M.genericallyFinite →
        (∀ y≠0,affineDim (M.fiber y)≤1) → (∀ i,M.outputs i=geometric (H.outputs i)) →
        (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
        ∃ Z : Set (Vec (Alg k) (f+4)),complexity Z ((f+4)+(4+max f 2+1)) ∧ codimAtLeast Z 2 ∧
          {x : Vec k (f+4) | ¬geomGrid Z x}={x | H.mapValue (e x).2≠0} ∧
          ∀ (ψ : AddChar k ℂ),ψ≠1 →
            rows (fun s : Vec k ((f+4)+(f+4)) ↦ scalarPiece ψ F {x | ¬geomGrid Z x}
              (fun _ _ a r ↦ a*r*(a+r)≠0) (front s) (back s)) (finiteSupportTable (singleLinePairRow f)) B C := by
  obtain ⟨d,p,T,pos,twist⟩ := twoEndpoint_topTwists twoEndpointGeometry top 4 f
  obtain ⟨a,family⟩ := twoEndpointFamily_complexity 4 f
  obtain ⟨A,count⟩ := finiteFieldConstructible_count a (4+2)
  obtain ⟨b₂,c₂⟩ := twoEndpointStratum_complexity 4 f 2
  obtain ⟨b₃,c₃⟩ := twoEndpointStratum_complexity 4 f 3
  let m := (4+f)+(f+4)
  let N := (f+4)+(f+4)
  let b := m+b₃
  let B := N+b₂+b₃+(d+b+d*b)+1
  let C := max A T
  refine ⟨C,N+Fintype.card (Fin 4)*(N+B)+Fintype.card (Fin 4),p,pos.trans_le (le_max_right ..),?_⟩
  intro k _ _ high F e H M line gen small defn form
  let K := Alg k
  let φ := algebraMap k K
  obtain ⟨V,rk,base⟩ := normalForms_singleLine_zeroFiber M line
  have cod0 : codimAtLeast {x | M.mapValue x=0} 2 := by
    refine Or.inr ⟨by decide,?_⟩
    change affineDim (M.fiber 0)≤_
    rw [base,subspace_affineDim,rk]
  obtain ⟨Z,cz,dz,mask⟩ := normalOutput_deletedLocus e H M defn cod0
  refine ⟨Z,cz,dz,mask,?_⟩
  intro ψ nt
  obtain ⟨E,ce,de,weight⟩ := twist k high H M defn ψ nt 3 (by decide)
  let R := normalPair_twistFrame e
  let L := (R.toMatrix'.map φ).mulVecLin
  have ontoL : Function.Surjective L := geometricQuotient_surjective R.toLinearMap R.surjective
  let head := LinearMap.funLeft K K (Fin.castAdd (f+4) : Fin (4+f) → Fin m)
  let P := head.comp L
  have onto : Function.Surjective P := (LinearMap.funLeft_surjective_of_injective K K _ (Fin.castAdd_injective _ _)).comp ontoL
  let S := twoEndpointStratum M
  have small₂ : dimAtMost (S 2) (8:ℕ) := dimAtMost_subset (fun z hz ↦
    (show affineDim (twoEndpointFiber M (front z) (back z))=2 from hz.2).ge) (quaternaryEndpoints_largeFibres_dimension M)
  have cod₂ : codimAtLeast (S 2) (f-4) := Or.inr ⟨by omega,(affineDim_le_of_dimAtMost small₂).trans
    (by exact_mod_cast (show 8≤4+f-(f-4) by omega))⟩
  have cod₃ : codimAtLeast (S 3) (f-1) := by
    have sub : S 3⊆{z : Vec K (4+f) | affineDim (twoEndpointFiber M (front z) (back z))=3} := fun _ hz ↦ hz.2
    rcases quaternaryEndpoints_threeDimensional_codim M gen small with empty | ⟨cap,dim⟩
    · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ sub))
    exact Or.inr ⟨cap,(affineDim_mono sub).trans dim⟩
  let W := joint E ∩ head ⁻¹' S 3
  have cx : complexity W (d+b+d*b) := ce.inter (complexity_linearPullback head (c₃ K M))
  have dim₃ : dimAtMost (S 3) (5:ℕ) := by
    rcases cod₃ with empty | ⟨_,dim⟩
    · exact Or.inl empty
    exact dimAtMost_of_affineDim_le _ (dim.trans (by exact_mod_cast (show 4+f-(f-1)≤5 by omega)))
  have topCod : codimAtLeast W (f+2) := by
    apply Or.inr
    refine ⟨by omega,?_⟩
    rw [show (4+f)+(f+4)-(f+2)=5+(f+1) by omega]
    apply affineDim_le_of_dimAtMost
    apply incidence_dimension_over_head W cx (S 3) dim₃ (fun _ h ↦ h.2)
    intro z
    by_cases hit : z∈S 3
    · apply dimAtMost_subset (T:=E z)
      · intro w hw
        have v : back (Fin.append z w)∈E (front (Fin.append z w)) := hw.1
        rwa [show front (Fin.append z w)=z from funext (Fin.append_left _ _),
          show back (Fin.append z w)=w from funext (Fin.append_right _ _)] at v
      · rcases de z hit.2 with empty | ⟨_,dim⟩
        · exact Or.inl empty
        exact dimAtMost_of_affineDim_le _ (dim.trans (by exact_mod_cast (show f+4-3≤f+1 by omega)))
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hit
        ((show head (Fin.append z w)=z from funext (Fin.append_left _ _)) ▸ hw.2))
  let U : Fin 4 → Set (Vec K N) := ![Set.univ,P ⁻¹' S 2,P ⁻¹' S 3,L ⁻¹' W]
  apply rows_of_finiteSupports (b:=B) (singleLinePairRow f) U _ C
  · intro i; fin_cases i <;> simp [singleLinePairRow] <;> omega
  · intro i
    fin_cases i
    · let all : Chart K N := ⟨[],[]⟩
      exact ⟨by dsimp [B];omega,[all],by simp [B],by simp [all,Chart.bounded],by simp [U,all,Chart.carrier]⟩
    · exact (complexity_linearPullback P (c₂ K M)).enlarge (by dsimp [B];omega)
    · exact (complexity_linearPullback P (c₃ K M)).enlarge (by dsimp [B];omega)
    · exact (complexity_linearPullback L cx).enlarge (by dsimp [B];omega)
  · intro i
    fin_cases i
    · exact Or.inr ⟨Nat.zero_le _,by simp [U,singleLinePairRow,affineDim_univ]⟩
    · exact codimAtLeast_surjectivePreimage P onto cod₂
    · exact codimAtLeast_surjectivePreimage P onto cod₃
    · exact codimAtLeast_surjectivePreimage L ontoL topCod
  intro u
  let z := Fin.append (e (front u)).2 (normalCovector e (back u))
  let w := Fin.append (e (front u)).1 (tangentCovector e (back u))
  let y := extendVec φ z
  let v := extendVec φ w
  let X := twoEndpointFiber M (front y) (back y)
  let q := residueSize k
  let G := scalarPiece ψ F {x | ¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front u) (back u)
  let T' := ‖twoEndpointTrace H M ψ z w‖
  have qpos : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have frame : L (extendVec φ u)=Fin.append y v := by
    rw [show L (extendVec φ u)=_ from geometricQuotient_extendVec R.toLinearMap u,show R.toLinearMap u=Fin.append z w from normalPair_twistFrame_apply e u]
    funext j;cases j using Fin.addCases <;> simp only [y,v,φ,extendVec,Fin.append_left,Fin.append_right] <;> rfl
  have headEq : P (extendVec φ u)=y := by
    change head (L (extendVec φ u))=y
    rw [frame];exact funext (Fin.append_left _ _)
  have amp {j : ℝ} (bound : T'≤C*q^j) : ‖G‖≤C*q^((f:ℝ)-2+j) := by
    unfold G
    rw [mask,maskedEndpointPair_trace F e H M defn form ψ nt,norm_mul,norm_mul,norm_pow,norm_inv,norm_pow,Complex.norm_natCast]
    change q⁻¹^2*q^f*T'≤_
    apply (mul_le_mul_of_nonneg_left bound (mul_nonneg (sq_nonneg _) (pow_nonneg qpos.le _))).trans
    rw [Real.rpow_add qpos,Real.rpow_sub qpos,Real.rpow_natCast,Real.rpow_two]
    exact le_of_eq (by field_simp)
  have cxX : complexity X a := by simpa only [endpointFamily_fibre] using (family K M).fibre y
  have num (i : ℕ) (cap : dimAtMost X i) : ‖G‖≤C*q^((f:ℝ)-2+i) := by
    apply amp
    rw [Real.rpow_natCast]
    exact (endpointPhaseSum_le_card ψ _ _).trans (((count k X i cxX cap).2).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg qpos.le _)))
  change ∃ i,extendVec φ u∈U i ∧ ‖G‖≤C*q^(singleLinePairRow f i).1
  by_cases one : dimAtMost X 1
  · exact ⟨0,Set.mem_univ _,by simpa [singleLinePairRow,show (f:ℝ)-2+1=f-1 by ring] using num 1 one⟩
  by_cases two : dimAtMost X 2
  · refine ⟨1,?_,by simpa [singleLinePairRow] using num 2 two⟩
    change P (extendVec φ u)∈S 2
    rw [headEq];exact attainedDimension (j:=1) two one
  have dim := (quaternaryEndpoints_singleLine M line small (front y) (back y)).1
  obtain ⟨ne,hd⟩ := attainedDimension (j:=2) dim two
  have hit : y∈S 3 := ⟨ne,hd⟩
  by_cases special : geomGrid (E y) w
  · refine ⟨3,?_,by simpa [singleLinePairRow,show (f:ℝ)-2+3=f+1 by ring] using num 3 dim⟩
    change L (extendVec φ u)∈W
    rw [frame]
    refine ⟨?_,by
      change head (Fin.append y v)∈S 3
      rw [show head (Fin.append y v)=y from funext (Fin.append_left _ _)]
      exact hit⟩
    change back (Fin.append y v)∈E (front (Fin.append y v))
    rwa [show front (Fin.append y v)=y from funext (Fin.append_left _ _),
      show back (Fin.append y v)=v from funext (Fin.append_right _ _)]
  refine ⟨2,show P (extendVec φ u)∈S 3 from headEq ▸ hit,?_⟩
  have half := amp (((weight z w hd).2 special).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg qpos.le _)))
  change ‖G‖≤C*q^((f:ℝ)+1/2)
  convert half using 3
  norm_num
  ring

end DimensionGrowth
