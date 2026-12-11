/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteBaseTopSupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteBaseTrace
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseNonoppositeRows
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! The four-normal rows for a finite geometric projective base in a ground residue-field frame.
The fifth-scale budget holds at each of four through ten outputs, including all zero endpoints and
exceptional positive-dimensional levels. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

def quaternaryFiniteBaseRow (f : ℕ) : Fin 5 → ℝ × ℕ :=
  ![((f-1:ℕ),0),((f:ℝ),f-4),((f:ℝ)+1/2,f-1),((f+1:ℕ),f+2),((f+1:ℕ),4+f-1)]

def quaternaryFiniteBaseTable (f : ℕ) : List (ℝ × ℕ) := finiteSupportTable (quaternaryFiniteBaseRow f)

theorem quaternaryFiniteBaseTable_fifth (f : ℕ) (lo : 4≤f) (hi : f≤10) :
    ∀ a∈quaternaryFiniteBaseTable f, 6*a.1-a.2≤5*(f:ℝ)+4 := by
  intro a mem
  obtain ⟨i,rfl⟩ := (finiteSupportTable_mem _ _).mp mem
  have cap : (f:ℝ)≤10 := by exact_mod_cast hi
  fin_cases i <;> simp [quaternaryFiniteBaseRow,Nat.cast_sub (by omega : 1≤f),Nat.cast_sub lo] <;> linarith

/-- It suffices to know the codimension of the three-dimensional two-nonzero-endpoint stratum.
The residual and every point at either zero endpoint stay in the original sum. -/
theorem quaternaryFiniteBase_nonoppositeRows_of_codim (f : ℕ) (enough : 4≤f) (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists) :
    ∃ (C : ℝ) (b p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (F : Poly k (f+4)) (e : Vec k (f+4) ≃ₗ[k] (Vec k f × Vec k 4))
        (H : NormalForms k 4 f) (M : NormalForms (Alg k) 4 f), M.base.Finite → codimAtLeast (twoEndpointStratum M 3) (f-1) →
        (∀ i,M.outputs i=geometric (H.outputs i)) →
        (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
        ∀ (ψ : AddChar k ℂ), ψ≠1 → rows (fun s : Vec k ((f+4)+(f+4)) ↦
          scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0) (front s) (back s)) (quaternaryFiniteBaseTable f) b C := by
  obtain ⟨A,_,count⟩ := normalPair_dimension_bound 4 f (by omega)
  obtain ⟨R,rp,remainder⟩ := finiteBase_pair_boundOfTrace_outputs f (by omega)
  obtain ⟨d,p₀,T,tp,topBound⟩ := twoEndpoint_topTwists endpoint top 4 f
  obtain ⟨d₂,two⟩ := fullEndpointStratum_complexity f 2
  obtain ⟨d₃,three⟩ := twoEndpointStratum_complexity 4 f 3
  obtain ⟨d₈,exception⟩ := quaternaryFinite_topSupport f d enough
  obtain ⟨d₉,zeros⟩ := endpointZeroParameters_complexity 4 f
  let C := max A (T+R)
  let s := f+4
  let B := (s+s+1)+d₂+d₃+d₈+d₉
  refine ⟨C,(s+s)+Fintype.card (Fin 5)*((s+s)+B)+Fintype.card (Fin 5),p₀,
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
  have cod₂ : codimAtLeast S₂ (f-4) := Or.inr ⟨by omega,by
    rw [show 4+f-(f-4)=8 by omega]
    exact affineDim_le_of_dimAtMost (dimAtMost_subset
    (S:=S₂) (fun z hz ↦ (show affineDim (fullEndpointFiber M (front z) (back z))=2 from hz.2).ge)
    (quaternaryFullEndpoints_largeFibres_dimension M))⟩
  let U : Fin 5 → Set (Vec K ((f+4)+(f+4))) := ![Set.univ,Q ⁻¹' S₂,Q ⁻¹' S₃,
    P ⁻¹' quaternaryFiniteTopLocus M E,Q ⁻¹' endpointZeroParameters M]
  apply rows_of_finiteSupports (b:=B) (quaternaryFiniteBaseRow f) U _ C (fun i ↦ by fin_cases i <;> simp [quaternaryFiniteBaseRow] <;> omega)
  · intro i
    fin_cases i
    · let whole : Chart K ((f+4)+(f+4)) := ⟨[],[]⟩
      exact ⟨by dsimp [B,s]; omega,[whole],by simp [B,s];omega,by simp [whole,Chart.bounded],by simp [U,whole,Chart.carrier]⟩
    · exact (complexity_linearPullback Q (two K M)).enlarge (by dsimp [B,s]; omega)
    · exact (complexity_linearPullback Q (three K M)).enlarge (by dsimp [B,s]; omega)
    · exact (complexity_linearPullback P cx₈).enlarge (by dsimp [B,s]; omega)
    · exact (complexity_linearPullback Q (zeros K M)).enlarge (by dsimp [B,s]; omega)
  · intro i
    fin_cases i
    · exact Or.inr ⟨by change 0≤_; omega,by simp [U,quaternaryFiniteBaseRow,affineDim_univ]⟩
    · exact codimAtLeast_surjectivePreimage Q surQ cod₂
    · exact codimAtLeast_surjectivePreimage Q surQ cod₃
    · exact codimAtLeast_surjectivePreimage P surP cod₈
    · exact codimAtLeast_surjectivePreimage Q surQ (endpointZeroParameters_codim M base)
  · intro s
    let h : Vec k (f+4) := front s
    let l : Vec k (f+4) := back s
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
    have hpv : front (n:=f) z'=p := pv ▸ (funext (Fin.append_left p v))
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
    have num (j : ℕ) (cap : dimAtMost S j) : D≤C*q^(f-2+j) :=
      (count k (f+4) F e M H.mapValue (fun x ↦ eval x H.residual) output form ψ nt h l j cap).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg qp.le _))
    change ∃ i,extendVec φ s∈U i ∧ D≤C*q^((quaternaryFiniteBaseRow f) i).1
    by_cases one : dimAtMost S 1
    · exact ⟨0,Set.mem_univ _,by simpa [quaternaryFiniteBaseRow,show f-2+1=f-1 by omega] using num 1 one⟩
    by_cases two : dimAtMost S 2
    · have baseTwo := attainedDimension (j:=1) two one
      refine ⟨1,?_,by simpa [quaternaryFiniteBaseRow,show f-2+2=f by omega] using num 2 two⟩
      change (fullEndpointFiber M (front (Q (extendVec φ s))) (back (Q (extendVec φ s)))).Nonempty ∧ _
      rw [qz,hpv,vpv]
      exact baseTwo
    have full := finiteBase_fullEndpoint_dimension M base p v
    have fullThree := (attainedDimension (j:=2) full.1 two).2
    have capThree : D≤C*q^(f-2+3:ℕ) := num 3 full.1
    have threeRow : D≤C*q^((f+1:ℕ):ℝ) := by
      simpa only [Real.rpow_natCast,show f-2+3=f+1 by omega] using capThree
    by_cases zero : geomGrid (endpointZeroParameters M) z
    · exact ⟨4,(show Q (extendVec φ s)∈endpointZeroParameters M from qz ▸ zero),
        threeRow⟩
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
    · refine ⟨3,?_,threeRow⟩
      change P (extendVec φ s)∈quaternaryFiniteTopLocus M E
      rw [pz]
      change back (Fin.append z' w')∈E (front (Fin.append z' w')) ∧ front (Fin.append z' w')∈S₃
      rw [show front (Fin.append z' w')=z' from funext (Fin.append_left z' w'),
        show back (Fin.append z' w')=w' from funext (Fin.append_right z' w')]
      exact ⟨special,stratum⟩
    refine ⟨2,(show Q (extendVec φ s)∈S₃ from qz ▸ stratum),?_⟩
    change D≤C*q^((f:ℝ)+1/2)
    have split := remainder k F e H M base defn form ψ nt h l zero
    have trace := (profile z w (by
      change affineDim (twoEndpointFiber M (front z') (back z'))=3
      rwa [hpv,vpv])).2 special
    have powCap : q^2≤q^((3:ℝ)-1/2) := by
      rw [←Real.rpow_natCast q 2]
      exact Real.rpow_le_rpow_of_exponent_le qo (by norm_num)
    have exponent : q^(f-2)*q^((3:ℝ)-1/2)=q^((f:ℝ)+1/2) := by
      rw [←Real.rpow_natCast q (f-2),←Real.rpow_add qp,Nat.cast_sub (by omega : 2≤f)]
      push_cast
      congr 1
      ring
    calc
      D ≤ q^(f-2)*(‖twoEndpointTrace H M ψ z w‖+R*q^2) := split
      _ ≤ q^(f-2)*(T*q^((3:ℝ)-1/2)+R*q^((3:ℝ)-1/2)) :=
        mul_le_mul_of_nonneg_left (add_le_add trace (mul_le_mul_of_nonneg_left powCap rp.le)) (pow_nonneg qp.le _)
      _ = (T+R)*q^((f:ℝ)+1/2) := by rw [←exponent];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg qp.le _)

/-- In the generically finite branch the exceptional output cone and its inverse image supply
the required f−1 conditions, including above one-dimensional nonzero levels. -/
theorem quaternaryFiniteBase_nonoppositeRows (f : ℕ) (enough : 4≤f)
    (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists) :
    ∃ (C : ℝ) (b p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (F : Poly k (f+4)) (e : Vec k (f+4) ≃ₗ[k] (Vec k f × Vec k 4))
        (H : NormalForms k 4 f) (M : NormalForms (Alg k) 4 f), M.base.Finite → M.genericallyFinite →
        (∀ i,M.outputs i=geometric (H.outputs i)) →
        (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
        ∀ (ψ : AddChar k ℂ), ψ≠1 → rows (fun s : Vec k ((f+4)+(f+4)) ↦
          scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0) (front s) (back s))
          (quaternaryFiniteBaseTable f) b C := by
  obtain ⟨C,b,p,pos,estimate⟩ := quaternaryFiniteBase_nonoppositeRows_of_codim f enough endpoint top
  refine ⟨C,b,p,pos,?_⟩
  intro k _ _ high F e H M base gen
  have cod := quaternaryEndpoints_threeDimensional_codim M gen (fun y _ ↦
    affineDim_le_of_dimAtMost (normalForms_finiteBase_fibers M base y))
  exact estimate k high F e H M base (codim_subset (fun _ hz ↦ hz.2) cod le_rfl)

end DimensionGrowth
