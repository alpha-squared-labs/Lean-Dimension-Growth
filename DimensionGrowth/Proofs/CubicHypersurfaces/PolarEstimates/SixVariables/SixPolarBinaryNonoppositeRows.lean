/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryNonoppositeProfile
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryTwistCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports

/-! Nonopposite endpoint incidence scalar rows on the original twenty parameters
and the actual five-derivative open set, conditional only on `Claim.topDegreeTwists`. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel

private def binaryNonoppositeRow : Fin 5 → ℝ × ℕ := ![(5,0),(6,3),(6,4),(13/2,6),(7,8)]
def binaryNonoppositeTable : List (ℝ × ℕ) := finiteSupportTable binaryNonoppositeRow

theorem binaryNonoppositeTable_fifth : ∀ a∈binaryNonoppositeTable,6*a.1-a.2≤34 := by
  intro a mem
  obtain ⟨i,rfl⟩ := (finiteSupportTable_mem binaryNonoppositeRow a).mp mem
  fin_cases i <;> norm_num [binaryNonoppositeRow]

theorem scalarPiece_nonopposite_allRows (top : Claim.topDegreeTwists) :
    ∃ (C : ℝ) (B p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (M : SixPolarBinaryModel k) (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3))), M.factor≠0 →
      (∀ a w x,eval (e.symm (a,Fin.append w x)) F=dot a (M.ternary.mapValue x)+M.tailValue w x) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → rows (fun s : Vec k (10+10) ↦
        scalarPiece ψ F {y | M.ternary.mapValue (back (m:=2) (e y).2)≠0}
          (fun _ _ b r ↦ b*r*(b+r)≠0) (front s) (back s)) binaryNonoppositeTable B C := by
  classical
  obtain ⟨A,b₁,pa,reg⟩ := regularTransform_rows
  obtain ⟨D,b₂,p₀,pd,sing⟩ := zeroTransform_fifthProfile top
  let C := A+D
  let B := 21+b₁+b₂
  refine ⟨C,20+Fintype.card (Fin 5)*(20+B)+Fintype.card (Fin 5),max 2 p₀,add_pos pa pd,?_⟩
  intro k _ _ large M F e active form ψ nt
  let K := Alg k
  let φ := algebraMap k K
  have odd : ringChar k≠2 := (lt_of_le_of_lt (le_max_left ..) large).ne'
  obtain ⟨S,cs,ds,regular⟩ := reg k M odd
  obtain ⟨E₄,E₆,E₈,c₄,d₄,c₆,d₆,c₈,d₈,profile⟩ := sing k (lt_of_le_of_lt (le_max_right ..) large) M active ψ nt
  obtain ⟨L,sur,read⟩ := twist_parameterCoordinates e
  let H := (LinearMap.funLeft k k (Fin.castAdd 8 : Fin 12 → Fin 20)).comp L
  let N := (LinearMap.funLeft k k (Fin.castAdd 4 : Fin 8 → Fin 12)).comp H
  let P := (L.toMatrix'.map φ).mulVecLin
  let Q := (H.toMatrix'.map φ).mulVecLin
  let R := (N.toMatrix'.map φ).mulVecLin
  have surH : Function.Surjective H := (LinearMap.funLeft_surjective_of_injective k k _ (Fin.castAdd_injective 12 8)).comp sur
  have surN : Function.Surjective N := (LinearMap.funLeft_surjective_of_injective k k _ (Fin.castAdd_injective 8 4)).comp surH
  let U : Fin 5 → Set (Vec K 20) := ![Set.univ,R ⁻¹' S,Q ⁻¹' E₄,Q ⁻¹' E₆,P ⁻¹' E₈]
  apply rows_of_finiteSupports (n:=10) (b:=B) binaryNonoppositeRow U _ C (fun i ↦ by fin_cases i <;> decide)
  · intro i
    fin_cases i
    · let X : Chart K 20 := ⟨[],[]⟩
      exact ⟨by dsimp [B];omega,[X],by simp [B];omega,by simp [X,Chart.bounded],by simp [U,X,Chart.carrier]⟩
    · exact (complexity_linearPullback R cs).enlarge (by dsimp [B];omega)
    · exact (complexity_linearPullback Q c₄).enlarge (by dsimp [B];omega)
    · exact (complexity_linearPullback Q c₆).enlarge (by dsimp [B];omega)
    · exact (complexity_linearPullback P c₈).enlarge (by dsimp [B];omega)
  · intro i
    fin_cases i
    · exact Or.inr ⟨by decide,by simp [U,binaryNonoppositeRow,affineDim_univ]⟩
    · exact codimAtLeast_surjectivePreimage R (geometricQuotient_surjective N surN) ds
    · exact codimAtLeast_surjectivePreimage Q (geometricQuotient_surjective H surH) d₄
    · exact codimAtLeast_surjectivePreimage Q (geometricQuotient_surjective H surH) d₆
    · exact codimAtLeast_surjectivePreimage P (geometricQuotient_surjective L sur) d₈
  intro s
  let x : Vec k 10 := front s
  let y : Vec k 10 := back s
  let p : Vec k 3 := back (e x).2
  let v := normalCovector e y
  let h : Vec k 2 := front (e x).2
  let w : Vec k 2 := front (tangentCovector e y)
  let d := (e x).1
  let l : Vec k 3 := back (tangentCovector e y)
  let z := joinedBase p v h w
  let t := Fin.append z (Fin.append d l)
  let q := residueSize k
  have one : 1≤q := Nat.one_le_cast.mpr Fintype.card_pos
  have readL : L s=t := read s
  have readH : H s=z := by
    change (LinearMap.funLeft k k (Fin.castAdd 8 : Fin 12 → Fin 20)) (L s)=z
    rw [readL];exact funext (Fin.append_left z (Fin.append d l))
  have readN : N s=Fin.append p v := by
    change (LinearMap.funLeft k k (Fin.castAdd 4 : Fin 8 → Fin 12)) (H s)=Fin.append p v
    rw [readH];exact funext (Fin.append_left (Fin.append p v) (Fin.append h w))
  have pval : P (extendVec φ s)=extendVec φ t := (geometricQuotient_extendVec L s).trans (congrArg (extendVec φ) readL)
  have qval : Q (extendVec φ s)=extendVec φ z := (geometricQuotient_extendVec H s).trans (congrArg (extendVec φ) readH)
  have rval : R (extendVec φ s)=extendVec φ (Fin.append p v) := (geometricQuotient_extendVec N s).trans (congrArg (extendVec φ) readN)
  let G := M.regularTransform ψ p l v d h w
  let J := M.zeroTransform ψ p l v d h w
  have form' := M.scalarPiece_split F e form ψ nt x y
  dsimp only at form'
  rw [form']
  change ∃ i,geomGrid (U i) s ∧ ‖G+J‖≤C*q^(binaryNonoppositeRow i).1
  have g := regular ψ nt p l v d h w
  have j := profile p l v d h w
  have combine {r : ℝ} (g : ‖G‖≤A*q^r) (j : ‖J‖≤D*q^r) : ‖G+J‖≤C*q^r := by
    rw [show C=A+D from rfl,add_mul]
    exact (norm_add_le ..).trans (add_le_add g j)
  have lift {n : ℕ} {r : ℝ} (ord : (n:ℝ)≤r) : A*q^n≤A*q^r := by
    rw [←Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one ord) pa.le
  by_cases hi : geomGrid E₈ t
  · refine ⟨4,show P (extendVec φ s)∈E₈ from pval ▸ hi,?_⟩
    apply combine (g.1.trans (lift (by norm_num : (6:ℝ)≤7)))
    simpa using j.1
  by_cases mid : geomGrid E₆ z
  · exact ⟨3,show Q (extendVec φ s)∈E₆ from qval ▸ mid,
      combine (g.1.trans (lift (by norm_num : (6:ℝ)≤13/2))) (j.2.2.2 hi)⟩
  by_cases lo : geomGrid E₄ z
  · refine ⟨2,show Q (extendVec φ s)∈E₄ from qval ▸ lo,?_⟩
    apply combine (g.1.trans (lift (by norm_num : (6:ℝ)≤6)))
    simpa using j.2.2.1 mid
  by_cases rg : geomGrid S (Fin.append p v)
  · refine ⟨1,show R (extendVec φ s)∈S from rval ▸ rg,?_⟩
    apply combine (g.1.trans (lift (by norm_num : (6:ℝ)≤6)))
    apply (j.2.2.1 mid).trans
    change D*q^6≤D*q^(6:ℝ)
    norm_num
  refine ⟨0,Set.mem_univ _,?_⟩
  apply combine
  · simpa [binaryNonoppositeRow,G,q] using g.2 rg
  · simpa [binaryNonoppositeRow,J,q] using j.2.1 lo

end DimensionGrowth.SixPolarBinaryModel
