/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoLinearSupports
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoSupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryTraceRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryTraceRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankThreeRows
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointFreePhase
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient

/-! The four original nonopposite scalar rows for a rank-two centre of
the ternary Veronese projection. The supports on the sixteen original
displacement and frequency coordinates are chosen before the additive
character. The fourth row includes the three exceptional subspaces in
the binary plane as well as the simultaneous scalar-phase equations. -/

public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth

private theorem rankTwo_fourRows_mem (a : ℝ × ℕ) :
    a∈fiveTernaryNonoppositeTable ↔ a=(3,0) ∨ a=(4,1) ∨ a=(9/2,4) ∨ a=(5,6) := by
  rw [fiveTernaryNonoppositeTable, finiteSupportTable_mem]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [fiveTernaryNonoppositeRow]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

/-- The geometric exceptional supports are simultaneous for all
nontrivial characters of the finite field. The amplitude constant
and complexity bound are chosen before the field and the cubic. -/
theorem fiveTernary_rankTwo_uniformFrameRows :
    ∃ (C : ℝ) (b : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (F : Poly k 8)
      (e : Vec k 8 ≃ₗ[k] (Vec k 5 × Vec k 3)) (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5),
      ternaryProjectionRank 2 H → ternaryProjectionRank 2 M → (∀ i, M.outputs i=geometric (H.outputs i)) →
      M.residual=geometric H.residual →
      (∀ a x, eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
      ∃ U : ℝ × ℕ → Set (Vec (Alg k) 16),
        (∀ a ∈ fiveTernaryNonoppositeTable, complexity (U a) b ∧ codimAtLeast (U a) a.2) ∧
        ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ z : Vec k (8+8), ∃ a ∈ fiveTernaryNonoppositeTable,
          geomGrid (U a) z ∧
          ‖scalarPiece ψ F Set.univ (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)‖ ≤
            C*residueSize k^a.1 := by
  obtain ⟨C, cp, bound⟩ := normalPair_dimension_bound 3 5 (by decide)
  obtain ⟨A, _, scalar⟩ := fiveTernary_rankTwo_scalarBounds
  obtain ⟨t, cover⟩ := largeFibreCover (3+5) (3+2) ((3+5)+(3+2)+(5+5)+1) 7 0
  obtain ⟨d, exc⟩ := fiveRankThreeExceptional_complexity
  let c := max (max C A) 28
  let b := 17+(16+t)+(16+34)+(16+(102+d))
  have cC : C≤c := (le_max_left ..).trans (le_max_left ..)
  have cA : A≤c := (le_max_right ..).trans (le_max_left ..)
  have c28 : 28≤c := le_max_right ..
  refine ⟨c,b,cp.trans_le cC,?_⟩
  intro k _ _ _ F e H M rat geo defn resid form
  let K := Alg k
  let φ := algebraMap k K
  have odd : ringChar k≠2 := fun eq ↦ (NeZero.ne (2:k)) (by
    simpa only [eq,Nat.cast_ofNat] using (ringChar.Nat.cast_ringChar : (ringChar k:k)=0))
  have two : (2:K)≠0 := by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))
  have output (x) : extendVec φ (H.mapValue x)=M.mapValue (extendVec φ x) := by
    funext i
    change φ (eval x (H.outputs i))=eval _ (M.outputs i)
    rw [defn]; exact MvPolynomial.map_eval φ x _
  obtain ⟨S,T,Ω,est⟩ := scalar k odd H rat
  obtain ⟨V,W,cv,dv,cw,dw,special⟩ := fiveTernary_rankTwo_linearSupports S T Ω
  obtain ⟨L,onto,read⟩ := jointFrame e
  obtain ⟨N,sur,take⟩ := normalPair_parameterProjection e
  let P := (L.toMatrix'.map φ).mulVecLin
  let Q := (N.toMatrix'.map φ).mulVecLin
  have ontoP : Function.Surjective P := geometricQuotient_surjective L onto
  have ontoQ : Function.Surjective Q := geometricQuotient_surjective N sur
  obtain ⟨Y,cy,dy,on⟩ := cover K _ (fullEndpointFamily_complexity M) (fullEndpointFamily_dimension M)
  let U (a : ℝ × ℕ) : Set (Vec K 16) :=
    if a.2=6 then P ⁻¹' (W ∪ fiveRankThreeExceptional M) else
    if a.2=4 then P ⁻¹' V else if a.2=1 then Q ⁻¹' Y else Set.univ
  have e0 : U (3,0)=Set.univ := by simp [U]
  have e1 : U (4,1)=Q ⁻¹' Y := by simp [U]
  have e2 : U (9/2,4)=P ⁻¹' V := by simp [U]
  have e3 : U (5,6)=P ⁻¹' (W ∪ fiveRankThreeExceptional M) := by simp [U]
  refine ⟨U,?_,?_⟩
  · intro a mem
    rcases (rankTwo_fourRows_mem a).mp mem with rfl | rfl | rfl | rfl
    · rw [e0]
      let whole : Chart K 16 := ⟨[],[]⟩
      have cx : complexity (Set.univ : Set (Vec K 16)) 17 :=
        ⟨by decide,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
      exact ⟨cx.enlarge (by dsimp [b];omega), Or.inr ⟨by decide,by simp [affineDim_univ]⟩⟩
    · rw [e1]
      exact ⟨(complexity_linearPullback Q cy).enlarge (by dsimp [b];omega),
        codimAtLeast_surjectivePreimage Q ontoQ (Or.inr ⟨by decide,affineDim_le_of_dimAtMost dy⟩)⟩
    · rw [e2]
      exact ⟨(complexity_linearPullback P cv).enlarge (by dsimp [b];omega),
        codimAtLeast_surjectivePreimage P ontoP (Or.inr ⟨by decide,affineDim_le_of_dimAtMost dv⟩)⟩
    · rw [e3]
      have both := dimAtMost_union dw (fiveTernary_rankTwoExceptional_dimension M geo two)
      exact ⟨(complexity_linearPullback P (complexity_union_add cw (exc K M))).enlarge (by dsimp [b];omega),
        codimAtLeast_surjectivePreimage P ontoP (Or.inr ⟨by decide,affineDim_le_of_dimAtMost both⟩)⟩
  intro ψ nt z
  let h : Vec k 8 := front z
  let l : Vec k 8 := back z
  let c₀ := (e h).1
  let p₀ := (e h).2
  let w₀ := tangentCovector e l
  let v₀ := normalCovector e l
  let x : Vec k (5+3) := Fin.append c₀ w₀
  let y : Vec k (3+5) := Fin.append p₀ v₀
  let X := extendVec φ x
  let Y₀ := extendVec φ y
  let p := extendVec φ p₀
  let v := extendVec φ v₀
  let Z := fullEndpointFiber M p v
  have extPair {m n : ℕ} (g : Vec k m) (u : Vec k n) :
      extendVec φ (Fin.append g u)=Fin.append (extendVec φ g) (extendVec φ u) := by
    funext i
    cases i using Fin.addCases <;> simp [extendVec]
  have px : P (extendVec φ z)=Fin.append X Y₀ :=
    (geometricQuotient_extendVec L z).trans ((congrArg (extendVec φ) (read z)).trans (extPair x y))
  have transfer (B : Set (Vec K 16)) (hz : geomGrid B (Fin.append x y)) :
      P (extendVec φ z)∈B := by rw [px,←extPair x y];exact hz
  have qy : Q (extendVec φ z)=Y₀ := (geometricQuotient_extendVec N z).trans (congrArg (extendVec φ) (take z))
  have yy : Y₀=Fin.append p v := extPair _ _
  have xx : X=Fin.append (extendVec φ c₀) (extendVec φ w₀) := extPair _ _
  let q := residueSize k
  let D := ‖scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0) h l‖
  have num (j : ℕ) (dim : dimAtMost Z j) : D≤c*q^(3+j) :=
    (bound k 8 F e M H.mapValue (fun t ↦ eval t H.residual) output form ψ nt h l j dim).trans
      (mul_le_mul_of_nonneg_right cC (by dsimp [residueSize];positivity))
  change ∃ a∈fiveTernaryNonoppositeTable,geomGrid (U a) z ∧ D≤c*q^a.1
  have row {a : ℝ × ℕ} (mem : a=(3,0) ∨ a=(4,1) ∨ a=(9/2,4) ∨ a=(5,6))
      (inside : geomGrid (U a) z) (size : D≤c*q^a.1) :
      ∃ a∈fiveTernaryNonoppositeTable,geomGrid (U a) z ∧ D≤c*q^a.1 :=
    ⟨_,(rankTwo_fourRows_mem a).mpr mem,inside,size⟩
  by_cases zero : dimAtMost Z 0
  · exact row (a:=(3,0)) (by simp) (e0 ▸ Set.mem_univ _) (by simpa using num 0 zero)
  have mid : geomGrid (U (4,1)) z := by
    change extendVec φ z∈U (4,1)
    rw [e1,Set.mem_preimage,qy]
    apply on
    change ¬dimAtMost {s | Fin.append Y₀ s∈fullEndpointFamily M} (0:ℕ)
    rwa [fullEndpointFamily_fibre,yy,hd,tl]
  by_cases small : dimAtMost Z 1
  · exact row (a:=(4,1)) (by simp) mid (by simpa using num 1 small)
  have cap : dimAtMost Z 2 := (fiveTernary_rankTwo_fullGeometry M geo two).1 p v
  have high : Z.Nonempty ∧ affineDim Z=2 := by
    rcases cap with empty | ⟨r,eq,le⟩
    · exact (small (Or.inl empty)).elim
    have rt : r=2 := by by_contra ne;exact small (Or.inr ⟨r,eq,by omega⟩)
    exact ⟨Set.ne_empty_iff_nonempty.mp (fun em ↦ small (Or.inl em)),by simpa [rt] using eq⟩
  let phase := ternaryScalarFibreSum ψ H.mapValue H.residual c₀ p₀ v₀ w₀
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have norm : D=q^3*‖phase‖ := by
    have raw := normalPair_sumCoordinates F e H.mapValue (fun x ↦ eval x H.residual) form ψ nt h l
    rw [show D=‖_‖ from congrArg norm raw,norm_mul,norm_mul,norm_pow,norm_inv,norm_pow,Complex.norm_natCast]
    change q⁻¹^2*q^5*_ = _
    rw [show q⁻¹^2*q^5=q^3 by field_simp];rfl
  by_cases off : dot c₀ (H.mapValue p₀)+eval p₀ H.residual≠0 ∨ dot c₀ v₀+dot w₀ p₀≠0
  · obtain ⟨outside,inside⟩ := est ψ nt c₀ p₀ v₀ w₀ off
    by_cases plane : (S p₀) 2=0 ∧ binaryPlaneFrequency (T v₀)
    · obtain ⟨inV,top⟩ := special c₀ w₀ p₀ v₀ plane.1 plane.2
      by_cases bad : p₀=0 ∨ v₀=0 ∨ binaryPlaneFront (rankTwoDualFrame T c₀)+Ω p₀=0
      · apply row (a:=(5,6)) (by simp) _ (by simpa using num 2 cap)
        change extendVec φ z∈U (5,6)
        rw [e3,Set.mem_preimage]
        exact Or.inl (transfer W (top bad))
      push Not at bad
      have val := inside plane bad.1 bad.2.1 bad.2.2
      apply row (a:=(9/2,4)) (by simp)
      · change extendVec φ z∈U (9/2,4)
        rw [e2,Set.mem_preimage]
        exact transfer V inV
      change D≤c*q^(9/2:ℝ)
      have qone : (1:ℝ) ≤ (Fintype.card k:ℝ) := by
        exact_mod_cast (show 1 ≤ Fintype.card k from Fintype.card_pos)
      have sq : 1≤Real.sqrt q := Real.one_le_sqrt.mpr qone
      rw [norm]
      calc
        _ ≤ q^3*(q*(2*Real.sqrt q+26)) := mul_le_mul_of_nonneg_left val (pow_nonneg qp.le _)
        _ ≤ q^3*(q*(28*Real.sqrt q)) := by gcongr; linarith
        _ = 28*q^(9/2:ℝ) := by
          rw [show (9/2:ℝ)=4+1/2 by norm_num,Real.rpow_add qp,Real.rpow_ofNat,←Real.sqrt_eq_rpow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right c28 (Real.rpow_nonneg qp.le _)
    · apply row (a:=(4,1)) (by simp) mid
      change D≤c*q^(4:ℝ)
      rw [norm,Real.rpow_ofNat]
      calc
        _ ≤ q^3*(A*q) := mul_le_mul_of_nonneg_left (outside plane) (pow_nonneg qp.le _)
        _ = A*q^4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right cA (pow_nonneg qp.le _)
  push Not at off
  apply row (a:=(5,6)) (by simp) _ (by simpa using num 2 cap)
  change extendVec φ z∈U (5,6)
  rw [e3,Set.mem_preimage,px]
  right
  rw [fiveRankThreeExceptional_mem]
  have pair {m : ℕ} (g u : Vec k m) : dot (extendVec φ g) (extendVec φ u)=φ (dot g u) := by
    simp [dot,extendVec]
  constructor
  · change (fullEndpointFiber M (front Y₀) (back Y₀)).Nonempty ∧ affineDim (fullEndpointFiber M (front Y₀) (back Y₀))=2
    rw [yy,hd,tl]
    exact high
  constructor
  · simp only [xx,yy,hd]
    rw [←output,resid,show eval p (geometric H.residual)=φ (eval p₀ H.residual) from (MvPolynomial.map_eval φ _ _).symm,
      pair,←map_add,off.1,map_zero]
  · simp only [xx,yy,hd,tl,p,v,pair,←map_add,off.2,map_zero]

/-- The actual four rows in the original cubic coordinates. -/
theorem fiveTernary_rankTwo_frameRows :
    ∃ (C : ℝ) (b : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (F : Poly k 8)
      (e : Vec k 8 ≃ₗ[k] (Vec k 5 × Vec k 3)) (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5),
      ternaryProjectionRank 2 H → ternaryProjectionRank 2 M → (∀ i,M.outputs i=geometric (H.outputs i)) →
      M.residual=geometric H.residual →
      (∀ a x, eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → rows (fun z : Vec k (8+8) ↦
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) fiveTernaryNonoppositeTable b C := by
  obtain ⟨C,b,pos,rows⟩ := fiveTernary_rankTwo_uniformFrameRows
  refine ⟨C,b,pos,?_⟩
  intro k _ _ _ F e H M rat geo defn resid form ψ nt
  obtain ⟨U,geometry,cover⟩ := rows k F e H M rat geo defn resid form
  exact ⟨U,geometry,cover ψ nt⟩

end DimensionGrowth
