/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankThreeScalarSum
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankThreeSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricFrames
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointFreePhase
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows

/-! The quarter-scale nonopposite table on the original sixteen
displacement and frequency coordinates of the full-rank five-output model. -/

public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth

private theorem hd {α : Type} {m n : ℕ} (x : Vec α m) (y : Vec α n) : front (Fin.append x y)=x :=
  funext (Fin.append_left x y)

private theorem tl {α : Type} {m n : ℕ} (x : Vec α m) (y : Vec α n) : back (Fin.append x y)=y :=
  funext (Fin.append_right x y)

private theorem jointFrame {k : Type} [Field k] (e : Vec k 8 ≃ₗ[k] (Vec k 5 × Vec k 3)) :
    ∃ L : Vec k 16 →ₗ[k] Vec k 16, Function.Surjective L ∧ ∀ z : Vec k (8+8),
      L z=Fin.append (Fin.append (e (front z)).1 (tangentCovector e (back z)))
        (Fin.append (e (front z)).2 (normalCovector e (back z))) := by
  let E := endpointDualCoordinates e
  let S := (splitEndpointCoordinates k 8 8).toLinearMap
  let J := e.toLinearMap.comp ((LinearMap.fst k _ _).comp S)
  let T := E.toLinearMap.comp ((LinearMap.snd k _ _).comp S)
  let join (a b : ℕ) := (splitEndpointCoordinates k a b).symm.toLinearMap
  let A := (join 5 3).comp (((LinearMap.fst k _ _).comp J).prod ((LinearMap.snd k _ _).comp T))
  let B := (join 3 5).comp (((LinearMap.snd k _ _).comp J).prod ((LinearMap.fst k _ _).comp T))
  let L := (join 8 8).comp (A.prod B)
  refine ⟨L,?_,fun _ ↦ rfl⟩
  intro z
  let x : Vec k (5+3) := front (n:=8) z
  let y : Vec k (3+5) := back (m:=8) z
  obtain ⟨h,hh⟩ := e.surjective (front x,front y)
  obtain ⟨l,hl⟩ := E.surjective (back y,back x)
  refine ⟨Fin.append h l,?_⟩
  change Fin.append (Fin.append (e (front (Fin.append h l))).1 (E (back (Fin.append h l))).2)
    (Fin.append (e (front (Fin.append h l))).2 (E (back (Fin.append h l))).1)=z
  rw [hd,tl,hh,hl]
  change Fin.append (Fin.append (front x) (back x)) (Fin.append (front y) (back y))=z
  rw [show Fin.append (front x) (back x)=x from Fin.append_castAdd_natAdd,
    show Fin.append (front y) (back y)=y from Fin.append_castAdd_natAdd]
  exact Fin.append_castAdd_natAdd

@[expose] def fiveRankThreeNonoppositeTable : List (ℝ × ℕ) := [(3,0),(4,1),(5,6)]

theorem fiveRankThreeNonopposite_quarter : ∀ a∈fiveRankThreeNonoppositeTable, 5*a.1-a.2≤19 := by
  intro a mem
  simp only [fiveRankThreeNonoppositeTable,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> norm_num

/-- The unmasked original scalar piece for a rational rank-three-centre
frame has three elementary quarter-scale rows. -/
theorem fiveTernary_rankThree_frameRows :
    ∃ (C : ℝ) (b : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (F : Poly k 8)
      (e : Vec k 8 ≃ₗ[k] (Vec k 5 × Vec k 3)) (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5),
      ternaryFullRankCentre H → ternaryFullRankCentre M → (∀ i,M.outputs i=geometric (H.outputs i)) →
      M.residual=geometric H.residual →
      (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → rows (fun z : Vec k (8+8) ↦
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) fiveRankThreeNonoppositeTable b C := by
  obtain ⟨C,cp,bound⟩ := normalPair_dimension_bound 3 5 (by decide)
  obtain ⟨A,ap,offBound⟩ := fiveTernary_rankThree_scalarBound
  obtain ⟨t,cover⟩ := largeFibreCover (3+5) (3+2) ((3+5)+(3+2)+(5+5)+1) 7 0
  obtain ⟨d,exc⟩ := fiveRankThreeExceptional_complexity
  let c := max C A
  let b := 17+(16+t)+(16+d)
  refine ⟨c,b,cp.trans_le (le_max_left ..),?_⟩
  intro k _ _ _ F e H M rat geo defn resid form ψ nt
  let K := Alg k
  let φ := algebraMap k K
  have two : (2:K)≠0 := by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))
  have output (x) : extendVec φ (H.mapValue x)=M.mapValue (extendVec φ x) := by
    funext i
    change φ (eval x (H.outputs i))=eval _ (M.outputs i)
    rw [defn];exact MvPolynomial.map_eval φ x _
  obtain ⟨L,onto,read⟩ := jointFrame e
  obtain ⟨N,sur,take⟩ := normalPair_parameterProjection e
  let P := (L.toMatrix'.map φ).mulVecLin
  let Q := (N.toMatrix'.map φ).mulVecLin
  have ontoP : Function.Surjective P := geometricQuotient_surjective L onto
  have ontoQ : Function.Surjective Q := geometricQuotient_surjective N sur
  have kp : finrank K P.ker=0 := by
    have rk := P.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ontoP,finrank_top,finrank_fin_fun] at rk; omega
  have kq : finrank K Q.ker=8 := by
    have rk := Q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ontoQ,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk; omega
  obtain ⟨Y,cy,dy,on⟩ := cover K _ (fullEndpointFamily_complexity M) (fullEndpointFamily_dimension M)
  let U (a : ℝ × ℕ) : Set (Vec K 16) :=
    if a.2=6 then P ⁻¹' fiveRankThreeExceptional M else if a.2=1 then Q ⁻¹' Y else Set.univ
  have e4 : U (3,0)=Set.univ := by simp [U]
  have e5 : U (4,1)=Q ⁻¹' Y := by simp [U]
  have e6 : U (5,6)=P ⁻¹' fiveRankThreeExceptional M := by simp [U]
  refine ⟨U,?_,?_⟩
  · intro a mem
    simp only [fiveRankThreeNonoppositeTable,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · rw [e4]
      let whole : Chart K 16 := ⟨[],[]⟩
      have cx : complexity (Set.univ : Set (Vec K 16)) 17 :=
        ⟨by decide,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
      exact ⟨cx.enlarge (by dsimp [b]; omega),Or.inr ⟨by decide,by simp [affineDim_univ]⟩⟩
    · rw [e5]
      refine ⟨(complexity_linearPullback Q cy).enlarge (by dsimp [b]; omega),Or.inr ⟨by decide,?_⟩⟩
      change affineDim (Q ⁻¹' Y)≤(15:WithBot ℕ∞)
      rw [affineDim_surjection_preimage Q ontoQ,kq]
      exact (add_le_add_left (affineDim_le_of_dimAtMost dy) _).trans_eq (by norm_num)
    · rw [e6]
      refine ⟨(complexity_linearPullback P (exc K M)).enlarge (by dsimp [b]; omega),Or.inr ⟨by decide,?_⟩⟩
      change affineDim (P ⁻¹' fiveRankThreeExceptional M)≤(10:WithBot ℕ∞)
      rw [affineDim_surjection_preimage P ontoP,kp,Nat.cast_zero,add_zero]
      exact affineDim_le_of_dimAtMost (fiveRankThreeExceptional_dimension M geo two)
  · intro z
    let h : Vec k 8 := front z
    let l : Vec k 8 := back z
    let x : Vec k (5+3) := Fin.append (e h).1 (tangentCovector e l)
    let y : Vec k (3+5) := Fin.append (e h).2 (normalCovector e l)
    let X := extendVec φ x
    let Y₀ := extendVec φ y
    let p := extendVec φ (e h).2
    let v := extendVec φ (normalCovector e l)
    let S := fullEndpointFiber M p v
    have extPair {m n : ℕ} (g : Vec k m) (u : Vec k n) :
        extendVec φ (Fin.append g u)=Fin.append (extendVec φ g) (extendVec φ u) := by
      funext i
      cases i using Fin.addCases <;> simp [extendVec]
    have px : P (extendVec φ z)=Fin.append X Y₀ :=
      (geometricQuotient_extendVec L z).trans ((congrArg (extendVec φ) (read z)).trans (extPair x y))
    have qy : Q (extendVec φ z)=Y₀ := (geometricQuotient_extendVec N z).trans (congrArg (extendVec φ) (take z))
    have yy : Y₀=Fin.append p v := extPair _ _
    have xx : X=Fin.append (extendVec φ (e h).1) (extendVec φ (tangentCovector e l)) := extPair _ _
    let q := residueSize k
    let D := ‖scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0) h l‖
    have num (j : ℕ) (dim : dimAtMost S j) : D≤c*q^(3+j) :=
      (bound k 8 F e M H.mapValue (fun t ↦ eval t H.residual) output form ψ nt h l j dim).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by dsimp [residueSize]; positivity))
    change ∃ a∈fiveRankThreeNonoppositeTable,extendVec φ z∈U a ∧ D≤c*q^a.1
    have mid (u : extendVec φ z∈U (4,1)) (val : D≤c*q^4) :
        ∃ a∈fiveRankThreeNonoppositeTable,extendVec φ z∈U a ∧ D≤c*q^a.1 :=
      ⟨(4,1),by simp [fiveRankThreeNonoppositeTable],u,by simpa using val⟩
    by_cases zero : dimAtMost S 0
    · exact ⟨(3,0),by simp [fiveRankThreeNonoppositeTable],e4 ▸ Set.mem_univ _,by simpa using num 0 zero⟩
    have hasMid : extendVec φ z∈U (4,1) := by
      rw [e5,Set.mem_preimage,qy]
      apply on
      change ¬dimAtMost {s | Fin.append Y₀ s∈fullEndpointFamily M} (0:ℕ)
      rwa [fullEndpointFamily_fibre,yy,hd,tl]
    by_cases small : dimAtMost S 1
    · exact mid hasMid (num 1 small)
    have cap : dimAtMost S 2 := (fiveTernary_rankThree_fullGeometry M geo two).1 p v
    have two : S.Nonempty ∧ affineDim S=2 := by
      rcases cap with empty | ⟨r,eq,le⟩
      · exact (small (Or.inl empty)).elim
      have rt : r=2 := by by_contra ne; exact small (Or.inr ⟨r,eq,by omega⟩)
      exact ⟨Set.ne_empty_iff_nonempty.mp (fun em ↦ small (Or.inl em)),by simpa [rt] using eq⟩
    have readF : eval h F=dot (e h).1 (H.mapValue (e h).2)+eval (e h).2 H.residual :=
      (congrArg (fun y ↦ eval y F) (e.symm_apply_apply h)).symm.trans (form (e h).1 (e h).2)
    have readPair : dot l h=dot (e h).1 (normalCovector e l)+dot (tangentCovector e l) (e h).2 := by
      have read := endpoint_dualFrame e l (e h).1 (e h).2
      rwa [e.symm_apply_apply,show dot (normalCovector e l) (e h).1=dot (e h).1 (normalCovector e l)
        from dotProduct_comm _ _] at read
    by_cases off : eval h F≠0 ∨ dot l h≠0
    · have phase := offBound k H rat ψ nt (e h).1 (e h).2 (normalCovector e l) (tangentCovector e l)
        (by rwa [readF,readPair] at off)
      have raw := normalPair_sumCoordinates F e H.mapValue (fun x ↦ eval x H.residual) form ψ nt h l
      have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
      have norm : D=q^3*‖ternaryScalarFibreSum ψ H.mapValue H.residual (e h).1 (e h).2 (normalCovector e l) (tangentCovector e l)‖ := by
        rw [show D=‖_‖ from congrArg norm raw,norm_mul,norm_mul,norm_pow,norm_inv,norm_pow,Complex.norm_natCast]
        change q⁻¹^2*q^5*_=_
        rw [show q⁻¹^2*q^5=q^3 by field_simp]
        rfl
      apply mid hasMid
      rw [norm]
      calc
        _ ≤ q^3*(A*q) := mul_le_mul_of_nonneg_left phase (pow_nonneg qp.le 3)
        _ = A*q^4 := by ring
        _ ≤ c*q^4 := mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg qp.le 4)
    push Not at off
    have base : Y₀∈fiveRankThreeFullStratum M 2 := by
      change (fullEndpointFiber M (front Y₀) (back Y₀)).Nonempty ∧ affineDim (fullEndpointFiber M (front Y₀) (back Y₀))=2
      rw [yy,hd,tl]; exact two
    have pair {m : ℕ} (g u : Vec k m) : dot (extendVec φ g) (extendVec φ u)=φ (dot g u) := by
      simp [dot,extendVec]
    have cubic : dot (extendVec φ (e h).1) (M.mapValue p)+eval p M.residual=0 := by
      rw [←output,resid,show eval p (geometric H.residual)=φ (eval (e h).2 H.residual) from (MvPolynomial.map_eval φ _ _).symm,
        pair,←map_add,←readF,off.1,map_zero]
    have pairing : dot (e h).1 (normalCovector e l)+dot (tangentCovector e l) (e h).2=0 := readPair.symm.trans off.2
    refine ⟨(5,6),by simp [fiveRankThreeNonoppositeTable],?_,by simpa using num 2 cap⟩
    rw [e6,Set.mem_preimage,px,fiveRankThreeExceptional_mem]
    refine ⟨base,?_,?_⟩
    · simpa only [xx,yy,hd,tl] using cubic
    · simp only [xx,yy,hd,tl,p,v,pair,←map_add,pairing,map_zero]

end DimensionGrowth
