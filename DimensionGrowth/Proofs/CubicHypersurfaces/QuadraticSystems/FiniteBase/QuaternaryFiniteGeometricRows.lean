/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteGeometricPair
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteBaseRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseNonoppositeRows
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! The four-normal finite-base rows in the physical displacement and frequency coordinates for a
possibly conjugate geometric frame. The only Fourier support input in the row assembly is the
sixth rank on the two nonzero outputs. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth

def quaternaryFiniteOpenPhase {k : Type} [Field k] {f : ℕ} (M : NormalForms (Alg k) 4 f)
    (z : Vec (Alg k) (4+f)) (w : Vec (Alg k) (f+4)) : Phase k 0 6 where
  domain _ := twoEndpointFiber M (front z) (back z)
  value _ x := eval (Fin.append z x) (twoEndpointResidualPolynomial M)+
    dot w (Fin.append (back (m:=4) (n:=2) x 1 • M.mapValue (front (m:=4) (n:=2) x+front z)) (front (m:=4) (n:=2) x))

/-- At the actual original parameters, freezing the geometric cubic
gives precisely the restricted phase used in compact excision. -/
theorem quaternaryFinite_openPhase_eq {k : Type} [Field k] {n f : ℕ}
    (E : Endpoint k n f 4) (ind : LinearIndependent (Alg k) E.H) (h l : Vec k n) :
    let M := endpointNormalForms E ind
    let j := algebraMap k (Alg k)
    let u := E.frame (extendVec j h)
    let v := normalCovector E.frame (extendVec j l)
    let w := tangentCovector E.frame (extendVec j l)
    geometricPolynomialPhase (twoEndpointFiber M u.2 v) (E.scalarSlicePolynomial h l 0)=
      quaternaryFiniteOpenPhase M (Fin.append u.2 v) (Fin.append u.1 w) := by
  intro M j u v w
  let z := Fin.append u.2 v
  have p : front (n:=f) z=u.2 := funext (Fin.append_left u.2 v)
  have freq : back (m:=4) z=v := funext (Fin.append_right u.2 v)
  have same (q : Vec (Alg k) 6) :
      eval q (E.scalarSlicePolynomial h l 0)=(quaternaryFiniteOpenPhase M z (Fin.append u.1 w)).value 0 q := by
    have original := congrArg (fun A : Phase k 0 6 ↦ A.value 0 q) (E.reduced_eq_scalarPolynomial h l true)
    change (E.reduced h l true).value 0 q=eval q (E.scalarSlicePolynomial h l 0) at original
    rw [←original]
    have residual := twoEndpointResidualPolynomial_eval (RingHom.id (Alg k)) M z q
    simp only [MvPolynomial.map_id,p] at residual
    change _=eval (Fin.append z q) (twoEndpointResidualPolynomial M)+
      dot (Fin.append u.1 w) (Fin.append (back (m:=4) (n:=2) q 1 • M.mapValue (front (m:=4) (n:=2) q+front z)) (front (m:=4) (n:=2) q))
    rw [residual,p]
    have split (a c : Vec (Alg k) f) (b d : Vec (Alg k) 4) : dot (Fin.append a b) (Fin.append c d)=dot a c+dot b d := by
      rw [dot,Fin.sum_univ_add (a:=f) (b:=4)]
      simp [dot,-Fin.natAdd_eq_addNat]
    rw [split]
    change _+_+back (m:=4) (n:=2) q 1*dot u.1 (fun i ↦ eval (front (m:=4) (n:=2) q+u.2) (E.H i))+
      dot (extendVec j l) (E.frame.symm (0,front (m:=4) (n:=2) q))=_
    rw [endpoint_dualFrame]
    have scale : dot u.1 (back (m:=4) (n:=2) q 1 • M.mapValue (front (m:=4) (n:=2) q+u.2))=back (m:=4) (n:=2) q 1*dot u.1 (M.mapValue (front (m:=4) (n:=2) q+u.2)) := dotProduct_smul ..
    rw [scale]
    change _+_+_+(v ⬝ᵥ 0+w ⬝ᵥ front (m:=4) (n:=2) q)=_
    rw [dotProduct_zero,zero_add]
    dsimp only [M,endpointNormalForms,NormalForms.mapValue,u,j,w]
    rw [add_assoc]
    rfl
  have dom : twoEndpointFiber M u.2 v=twoEndpointFiber M (front z) (back z) := by rw [p,freq]
  exact congrArg₂ (fun (D : Set (Vec (Alg k) 6)) (g : Vec (Alg k) 6 → Alg k) ↦
    (⟨fun _ ↦ D,fun _ ↦ g,fun _ _ ↦ 1⟩ : Phase k 0 6)) dom (funext same)

/-- The `Claim.fourierSupport` input is on the same geometric fibres and the same original
character as the sum. Only the fibre of dimension three and degree six
are required. -/
def quaternaryFiniteTopRankSupport (H : EtaleData) (f : ℕ) : Prop :=
  ∃ b p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
    ∀ (M : NormalForms (Alg k) 4 f) (ψ : AddChar k ℂ),ψ≠1 →
    ∃ S : Vec (Alg k) (4+f) → Set (Vec (Alg k) (f+4)),complexity (joint S) b ∧
      (∀ z,affineDim (twoEndpointFiber M (front z) (back z))=3 → codimAtLeast (S z) 3) ∧
      ∀ z w,affineDim (twoEndpointFiber M (front z) (back z))=3 → w∉S z →
        H.rank (quaternaryFiniteOpenPhase M z w) ψ 0 6=0

open EllipticArtinSchreier

/-- All five rows at both original unmasked endpoints. The base
projection and its twist coordinates are taken in the same geometric
frame. Codimension pulls back to the original joint parameter space. -/
theorem quaternaryFinite_geometricNonoppositeRows_of_codim (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι)) (f : ℕ) (lo : 4≤f)
    (top : quaternaryFiniteTopRankSupport (base.withGeometricRanks ι) f) :
    let n := f+4
    ∃ (C : ℝ) (b p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (E : Endpoint k n f 4) (ind : LinearIndependent (Alg k) E.H),
        E.normalOpen=Set.univ → (endpointNormalForms E ind).base.Finite →
        codimAtLeast (twoEndpointStratum (endpointNormalForms E ind) 3) (f-1) →
        ∀ (ψ : AddChar k ℂ),ψ≠1 → rows (fun s : Vec k (n+n) ↦ E.original ψ (front s) (back s) true)
          (quaternaryFiniteBaseTable f) b C := by
  intro n
  obtain ⟨d,p₀,rank⟩ := top
  obtain ⟨p₁,C,pos,estimate⟩ := quaternaryFinite_geometricPairAmplitude base ι orth n f
  obtain ⟨d₂,two⟩ := fullEndpointStratum_complexity f 2
  obtain ⟨d₃,three⟩ := twoEndpointStratum_complexity 4 f 3
  obtain ⟨d₈,exception⟩ := quaternaryFinite_topSupport f d lo
  obtain ⟨d₉,zeros⟩ := endpointZeroParameters_complexity 4 f
  let B := (n+n+1)+d₂+d₃+d₈+d₉
  refine ⟨C,(n+n)+Fintype.card (Fin 5)*((n+n)+B)+Fintype.card (Fin 5),max p₀ p₁,pos,?_⟩
  intro k _ _ high E ind mask finite s₃ ψ nt
  let K := Alg k
  let j := algebraMap k K
  let M := endpointNormalForms E ind
  let L := normalPair_twistFrame E.frame
  obtain ⟨Q,onto,read⟩ := normalPair_parameterProjection E.frame
  obtain ⟨S,cs,ds,off⟩ := rank k (by omega) M ψ nt
  obtain ⟨cs₈,ds₈⟩ := exception K M S s₃ cs ds
  have s₂ : codimAtLeast (fullEndpointStratum M 2) (f-4) := Or.inr ⟨by omega,by
    rw [show 4+f-(f-4)=8 by omega]
    exact affineDim_le_of_dimAtMost (dimAtMost_subset (S:=fullEndpointStratum M 2)
      (fun z hz ↦ (show affineDim (fullEndpointFiber M (front z) (back z))=2 from hz.2).ge)
      (quaternaryFullEndpoints_largeFibres_dimension M))⟩
  let U : Fin 5 → Set (Vec K (n+n)) := ![Set.univ,Q ⁻¹' fullEndpointStratum M 2,Q ⁻¹' twoEndpointStratum M 3,
    L ⁻¹' quaternaryFiniteTopLocus M S,Q ⁻¹' endpointZeroParameters M]
  apply rows_of_finiteSupports (b:=B) (quaternaryFiniteBaseRow f) U _ C
      (fun i ↦ by dsimp [n];fin_cases i <;> simp [quaternaryFiniteBaseRow] <;> omega)
  · intro i
    fin_cases i
    · let T : Chart K (n+n) := ⟨[],[]⟩
      exact ⟨by dsimp [B]; omega,[T],by simp [B];omega,by simp [T,Chart.bounded],by simp [U,T,Chart.carrier]⟩
    · exact (complexity_linearPullback Q (two K M)).enlarge (by dsimp [B];omega)
    · exact (complexity_linearPullback Q (three K M)).enlarge (by dsimp [B];omega)
    · exact (complexity_linearPullback L.toLinearMap cs₈).enlarge (by dsimp [B];omega)
    · exact (complexity_linearPullback Q (zeros K M)).enlarge (by dsimp [B];omega)
  · intro i
    fin_cases i
    · exact Or.inr ⟨by simp [quaternaryFiniteBaseRow],by simp [U,quaternaryFiniteBaseRow,affineDim_univ]⟩
    · exact codimAtLeast_surjectivePreimage Q onto s₂
    · exact codimAtLeast_surjectivePreimage Q onto s₃
    · exact codimAtLeast_surjectivePreimage L.toLinearMap L.surjective ds₈
    · exact codimAtLeast_surjectivePreimage Q onto (endpointZeroParameters_codim M finite)
  intro a
  let h := front (n:=n) a
  let l := back (m:=n) a
  let u := E.frame (extendVec j h)
  let v := normalCovector E.frame (extendVec j l)
  let z := Fin.append u.2 v
  let w := Fin.append u.1 (tangentCovector E.frame (extendVec j l))
  have hd : front (n:=f) z=u.2 := funext (Fin.append_left u.2 v)
  have tl : back (m:=4) z=v := funext (Fin.append_right u.2 v)
  have qz : Q (extendVec j a)=z := read _
  have lw : L (extendVec j a)=Fin.append z w := normalPair_twistFrame_apply E.frame _
  let D := fullEndpointFiber M u.2 v
  obtain ⟨num,save⟩ := estimate k (by omega) E ind mask ψ nt h l
  change ∃ i,extendVec j a∈U i ∧ ‖E.original ψ h l true‖≤C*residueSize k^((quaternaryFiniteBaseRow f) i).1
  by_cases one : dimAtMost D 1
  · refine ⟨0,Set.mem_univ _,?_⟩
    simpa [quaternaryFiniteBaseRow,Nat.cast_sub (by omega : 1≤f),show (f:ℝ)-2+1=f-1 by ring] using num 1 one
  by_cases two : dimAtMost D 2
  · refine ⟨1,?_,?_⟩
    · change Q (extendVec j a)∈fullEndpointStratum M 2
      rw [qz]
      simpa only [fullEndpointStratum,Set.mem_ofPred_eq,hd,tl] using (attainedDimension (j:=1) two one)
    · simpa [quaternaryFiniteBaseRow] using num 2 two
  have cap := (finiteBase_fullEndpoint_dimension M finite u.2 v).1
  have threeFull := (attainedDimension (j:=2) cap two).2
  have threeRow : ‖E.original ψ h l true‖≤C*residueSize k^((f+1:ℕ):ℝ) := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,show (f:ℝ)-2+3=f+1 by ring] using num 3 cap
  by_cases zero : z∈endpointZeroParameters M
  · exact ⟨4,(show Q (extendVec j a)∈endpointZeroParameters M from qz ▸ zero),threeRow⟩
  have away : ¬(M.mapValue u.2=0 ∧ v=0) := by
    change ¬(M.mapValue (front z)=0 ∧ back z=0) at zero
    rwa [hd,tl] at zero
  have dim := finiteBase_threeEndpoint_nonzero M finite u.2 v threeFull away
  have layer : z∈twoEndpointStratum M 3 := by
    change (twoEndpointFiber M (front z) (back z)).Nonempty ∧ affineDim (twoEndpointFiber M (front z) (back z))=3
    rw [hd,tl]
    refine ⟨Set.ne_empty_iff_nonempty.mp ?_,dim⟩
    intro empty
    rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at dim
    exact WithBot.bot_ne_coe dim
  by_cases special : w∈S z
  · refine ⟨3,?_,threeRow⟩
    change L (extendVec j a)∈quaternaryFiniteTopLocus M S
    rw [lw]
    change back (Fin.append z w)∈S (front (Fin.append z w)) ∧ front (Fin.append z w)∈twoEndpointStratum M 3
    rw [show front (Fin.append z w)=z from funext (Fin.append_left z w),
      show back (Fin.append z w)=w from funext (Fin.append_right z w)]
    exact ⟨special,layer⟩
  refine ⟨2,(show Q (extendVec j a)∈twoEndpointStratum M 3 from qz ▸ layer),save finite away ?_⟩
  rw [quaternaryFinite_openPhase_eq E ind h l]
  exact off z w layer.2 special


/-- For a generically finite quadratic map the exceptional output cone
supplies the codimension of the three-dimensional endpoint stratum. -/
theorem quaternaryFinite_geometricNonoppositeRows (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι)) (f : ℕ) (lo : 4≤f)
    (top : quaternaryFiniteTopRankSupport (base.withGeometricRanks ι) f) :
    let n := f+4
    ∃ (C : ℝ) (b p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (E : Endpoint k n f 4) (ind : LinearIndependent (Alg k) E.H),
        E.normalOpen=Set.univ → (endpointNormalForms E ind).base.Finite → (endpointNormalForms E ind).genericallyFinite →
        ∀ (ψ : AddChar k ℂ),ψ≠1 → rows (fun s : Vec k (n+n) ↦ E.original ψ (front s) (back s) true)
          (quaternaryFiniteBaseTable f) b C := by
  obtain ⟨C,b,p,cp,count⟩ := quaternaryFinite_geometricNonoppositeRows_of_codim base ι orth f lo top
  refine ⟨C,b,p,cp,?_⟩
  intro k _ _ high E ind mask finite gen ψ nt
  let M := endpointNormalForms E ind
  have cod := quaternaryEndpoints_threeDimensional_codim M gen (fun v _ ↦
    affineDim_le_of_dimAtMost (normalForms_finiteBase_fibers M finite v))
  exact count k high E ind mask finite (codim_subset (fun _ h ↦ h.2) cod le_rfl) ψ nt

end DimensionGrowth
