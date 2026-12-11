/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryZeroMask
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeOrigin
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixNonopposite
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports

/-! The zero ternary displacement correction is supported in codimension
eight. Zero total displacement contributes at most q^9 at the origin
of the twenty-dimensional parameter space. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] [Fintype k] (M : SixPolarBinaryModel k)

@[expose] def zeroCorrection (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3)))
    (ψ : AddChar k ℂ) (s : Vec k (10+10)) : ℂ :=
  let h := front s
  let l := back s
  let Z (U : Set (Vec k 10)) := scalarPiece ψ F U (fun _ _ b r ↦ r≠0 ∧ b= -r) h l
  if back (m:=2) (e h).2=0 then Z {x | M.ternary.mapValue (back (m:=2) (e x).2)≠0}-
    (if h=0 then 0 else Z Set.univ) else 0

private def correctionRow : Fin 3 → ℝ × ℕ := ![(5,0),(7,8),(9,20)]
def zeroCorrectionTable : List (ℝ × ℕ) := finiteSupportTable correctionRow

theorem zeroCorrectionTable_fifth : ∀ a∈zeroCorrectionTable,6*a.1-a.2≤34 := by
  intro a mem
  obtain ⟨i,rfl⟩ := (finiteSupportTable_mem correctionRow a).mp mem
  fin_cases i <;> norm_num [correctionRow]

theorem zeroCorrection_rows (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3)))
    (form : ∀ a w x,eval (e.symm (a,Fin.append w x)) F=dot a (M.ternary.mapValue x)+M.tailValue w x)
    (ψ : AddChar k ℂ) (nt : ψ≠1) : rows (M.zeroCorrection F e ψ) zeroCorrectionTable 209 2 := by
  classical
  let K := Alg k
  let φ := algebraMap k K
  obtain ⟨A,sur,read⟩ := normalPair_parameterProjection e
  let tail := LinearMap.funLeft k k (Fin.natAdd 2 : Fin 8 → Fin 10)
  let T := tail.comp A
  let P := (T.toMatrix'.map φ).mulVecLin
  have onto : Function.Surjective T := (LinearMap.funLeft_surjective_of_injective k k _ (Fin.natAdd_injective 8 2)).comp sur
  have readT (s : Vec k (10+10)) : T s=Fin.append (back (m:=2) (e (front s)).2) (normalCovector e (back s)) := by
    change tail (A s)=_
    rw [read]
    funext i
    fin_cases i <;> rfl
  have point (n : ℕ) : codimAtLeast ({0} : Set (Vec K n)) n :=
    Or.inr ⟨le_rfl,by simpa only [Nat.sub_self,Nat.cast_zero] using
      affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton (0:Vec K n)))⟩
  let U : Fin 3 → Set (Vec K 20) := ![Set.univ,P.ker,({0} : Set (Vec K 20))]
  apply rows_of_finiteSupports (n:=10) (b:=42) correctionRow U _ 2 (fun i ↦ by fin_cases i <;> decide)
  · intro i
    fin_cases i
    · let whole : Chart K 20 := ⟨[],[]⟩
      exact ⟨by decide,[whole],by simp,by simp [whole,Chart.bounded],by simp [U,whole,Chart.carrier]⟩
    · exact quadricZeroCentre_linearSpace_complexity _
    · exact quadricZeroCentre_linearSpace_complexity (⊥ : Submodule K (Vec K 20))
  · intro i
    fin_cases i
    · exact Or.inr ⟨by decide,by simp [U,correctionRow,affineDim_univ]⟩
    · exact codimAtLeast_surjectivePreimage P (geometricQuotient_surjective T onto) (point 8)
    · exact point 20
  intro s
  let h : Vec k 10 := front s
  let l : Vec k 10 := back s
  let p : Vec k 3 := back (e h).2
  let q := residueSize k
  let Z (V : Set (Vec k 10)) := scalarPiece ψ F V (fun _ _ b r ↦ r≠0 ∧ b= -r) h l
  let Z₀ := Z {x | M.ternary.mapValue (back (m:=2) (e x).2)≠0}
  let G := M.zeroCorrection F e ψ s
  have eq : G=(if p=0 then Z₀-(if h=0 then 0 else Z Set.univ) else 0) := rfl
  have one : 1≤q := Nat.one_le_cast.mpr Fintype.card_pos
  have q0 : 0≤q := by linarith
  have vanish (zero : G=0) : ∃ i,geomGrid (U i) s ∧ ‖G‖≤2*q^(correctionRow i).1 := by
    refine ⟨0,Set.mem_univ _,?_⟩
    rw [zero,norm_zero]
    positivity
  change ∃ i,geomGrid (U i) s ∧ ‖G‖≤2*q^(correctionRow i).1
  by_cases nz : p=0
  swap
  · exact vanish (by simpa [nz] using eq)
  rw [ite_eq_left nz] at eq
  obtain ⟨off,cap⟩ := M.scalarPiece_zeroTernary_maskError F e form ψ nt h l nz
  change ‖Z Set.univ-Z₀‖≤q^7 at cap
  rw [norm_sub_rev] at cap
  by_cases orig : h=0 ∧ l=0
  · obtain ⟨nh,nl⟩ := orig
    have pointMem : geomGrid (U 2) s := by
      have app : Fin.append h l=s := Fin.append_castAdd_natAdd
      have sz : s=0 := by rw [←app,nh,nl];funext i;fin_cases i <;> rfl
      change extendVec φ s=0
      rw [sz]
      exact funext (fun i ↦ map_zero φ)
    refine ⟨2,pointMem,?_⟩
    rw [eq,ite_eq_left nh,sub_zero]
    have diag : ‖Z Set.univ‖≤q^9 := by
      change ‖scalarPiece ψ F Set.univ _ h l‖≤q^9
      rw [nh,nl,scalarPiece_opposite_at_zero ψ nt,ite_eq_left rfl,norm_mul,norm_pow,Complex.norm_natCast]
      have cn : ‖(Fintype.card k:ℂ)-1‖=q-1 := by
        rw [show (Fintype.card k:ℂ)-1=(((q-1):ℝ):ℂ) by push_cast;rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
      rw [cn]
      change (q-1)*q^8≤q^9
      nlinarith [pow_nonneg q0 8,pow_succ q 8]
    have combine := norm_add_le (Z₀-Z Set.univ) (Z Set.univ)
    rw [sub_add_cancel] at combine
    change _≤2*q^(9:ℝ)
    rw [show (9:ℝ)=(9:ℕ) by norm_num,Real.rpow_natCast]
    linarith [pow_le_pow_right₀ one (by decide : 7≤9)]
  have cut : (if h=0 then 0 else Z Set.univ)=Z Set.univ := by
    by_cases nh : h=0
    · have nl : l≠0 := fun nl ↦ orig ⟨nh,nl⟩
      rw [ite_eq_left nh]
      change 0=scalarPiece ψ F Set.univ _ h l
      rw [nh,scalarPiece_opposite_at_zero ψ nt,ite_eq_right nl]
    exact ite_eq_right nh
  rw [cut] at eq
  by_cases nv : normalCovector e l=0
  · have mem : geomGrid (U 1) s := by
      change P (extendVec φ s)=0
      rw [show P (extendVec φ s)=_ from geometricQuotient_extendVec T s,readT]
      change extendVec φ (Fin.append p (normalCovector e l))=0
      rw [nz,nv]
      rw [show Fin.append (0:Vec k 3) (0:Vec k 5)=0 from by funext i;fin_cases i <;> rfl]
      exact funext (fun i ↦ map_zero φ)
    refine ⟨1,mem,?_⟩
    rw [eq]
    change _≤2*q^(7:ℝ)
    rw [show (7:ℝ)=(7:ℕ) by norm_num,Real.rpow_natCast]
    linarith [pow_nonneg q0 7]
  exact vanish (eq.trans (sub_eq_zero.mpr (sub_eq_zero.mp (off nv)).symm))

end DimensionGrowth.SixPolarBinaryModel
