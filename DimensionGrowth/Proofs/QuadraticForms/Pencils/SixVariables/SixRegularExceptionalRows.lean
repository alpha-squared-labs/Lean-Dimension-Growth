/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularConicAmplitude
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularFrequencyLine
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularNonconstantRows
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports

/-! On a prescribed proper closed frequency support, the scalars where κ
vanishes have the two required rows, with both original endpoints present. -/
@[expose] public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixRegularPencil
variable {k : Type} [Field k] [Fintype k]

def exceptionalScalars (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) (E : Set (Vec (Alg k) 8)) : Finset k :=
  let ι := algebraMap k (Alg k)
  let x := extendVec ι h
  let y := extendVec ι w
  univ.filter fun U ↦ U≠0 ∧ U∉constantScalars F P h w ∧
    2*ι U*eval x (geometric F)+dot y x=0 ∧ y+ι U • gradientAt (geometric F) x∈E

/-- The constants depend only on the input complexity. Outside a codimension
three set the contribution is O(q⁴), and on it the contribution is O(q^(9/2)). -/
theorem exceptionalScales_fitsFifth (b : ℕ) :
    ∃ (b' : ℕ) (C : ℝ), 0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      [NeZero (2:Alg k)] (F : Poly k 8) (P : Pencil k 6), geoForm 3 F → P.regular →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      ∀ (E : Set (Vec (Alg k) 8)), algebraicSet E → E≠Set.univ → complexity E b →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ringChar k≠2 →
      fitsFifth (n:=8) (fun z ↦ regularScalesPiece ψ F P (front z) (back z)
        (exceptionalScalars F P (front z) (back z) E)) C b' := by
  obtain ⟨B,shape⟩ := SixRegular.regularFrequencySupport_bounds b
  obtain ⟨A,one,count⟩ := SixRegular.exceptionalFrequencyScales_count b
  refine ⟨16+Fintype.card (Fin 2)*(16+(16+B))+Fintype.card (Fin 2),25*A,by linarith,?_⟩
  intro k _ _ _ _ _ F P geo reg model E closed proper complex ψ nt odd
  let support := SixRegular.regularFrequencySupport (geometric F) E
  have bounds := shape (Alg k) (geometric F) (geo.1.map _) geo.2 E closed proper complex
  let rows : Fin 2 → ℝ × ℕ := ![(4,0),(9/2,3)]
  let sets : Fin 2 → Set (Vec (Alg k) 16) := ![Set.univ,support]
  apply fitsFifth_of_finiteSupports (b:=16+B) rows sets
  · intro i; fin_cases i <;> norm_num [rows]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · let whole : Chart (Alg k) 16 := ⟨[],[]⟩
      exact ⟨by omega,[whole],by simp; omega,by simp [whole,Chart.bounded],by simp [sets,whole,Chart.carrier]⟩
    · exact bounds.1.enlarge (by omega)
  · intro i; fin_cases i
    · exact Or.inr ⟨by decide,by simp [rows,sets,affineDim_univ]⟩
    · exact bounds.2
  intro z
  let h : Vec k 8 := front z
  let w : Vec k 8 := back z
  let S := exceptionalScalars F P h w E
  let ι := algebraMap k (Alg k)
  let x := extendVec ι h
  let y := extendVec ι w
  let q := residueSize k
  have q₁ : 1≤q := by change (1:ℝ)≤Fintype.card k; exact_mod_cast Fintype.card_pos (α:=k)
  have qp : 0<q := by linarith
  have hS (u : k) (hu : u∈S) := (mem_filter.mp hu).2
  have first := nonconstantScales_bound ψ nt odd geo.1 P reg model h w S
    (fun u hu ↦ ⟨(hS u hu).1,(hS u hu).2.1⟩)
  have power : q^(7/2:ℝ)=q^3*Real.sqrt q := by
    rw [show (7/2:ℝ)=3+1/2 by norm_num, Real.rpow_add qp,Real.rpow_ofNat,Real.sqrt_eq_rpow]
  have est : ‖regularScalesPiece ψ F P h w S‖≤(S.card:ℝ)*(25*q^(7/2:ℝ)) := by
    apply first.trans
    change (S.card:ℝ)*q^3*(2*Real.sqrt q+23)≤_
    rw [power,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    nlinarith [mul_nonneg (pow_nonneg qp.le 3) (sub_nonneg.mpr (Real.one_le_sqrt.mpr q₁))]
  by_cases on : geomGrid support z
  · refine ⟨1,on,?_⟩
    change ‖regularScalesPiece ψ F P h w S‖≤25*A*q^(9/2:ℝ)
    have cap : (S.card:ℝ)≤q := Nat.cast_le.mpr S.card_le_univ
    have sum : q^(9/2:ℝ)=q*q^(7/2:ℝ) := by rw [show (9/2:ℝ)=1+7/2 by norm_num,Real.rpow_add qp,Real.rpow_one]
    rw [sum]
    calc
      _ ≤ q*(25*q^(7/2:ℝ)) := est.trans (mul_le_mul_of_nonneg_right cap (by positivity))
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr one) (mul_nonneg qp.le (Real.rpow_nonneg qp.le (7/2)))]
  · refine ⟨0,Set.mem_univ _,?_⟩
    change ‖regularScalesPiece ψ F P h w S‖≤25*A*q^(4:ℝ)
    have away : Fin.append x y∉support := by
      have eq : Fin.append x y=extendVec ι z := Fin.append_castAdd_natAdd (m:=8) (n:=8) (f:=extendVec ι z)
      rw [eq]; exact on
    let V := {u : Alg k | 2*u*eval x (geometric F)+dot y x=0 ∧ y+u • gradientAt (geometric F) x∈E}
    have rare : CardBound V A := count (Alg k) (geometric F) E closed complex x y away
    have inc : ι '' (S : Set k) ⊆ V := by
      rintro _ ⟨u,hu,rfl⟩; exact (hS u hu).2.2
    have size := Set.ncard_le_ncard inc rare.1
    rw [Set.ncard_image_of_injective _ ι.injective,Set.ncard_coe_finset] at size
    have cap := (Nat.cast_le (α:=ℝ)).mpr size |>.trans rare.2
    have pow_le := Real.rpow_le_rpow_of_exponent_le q₁ (by norm_num : (7/2:ℝ)≤4)
    calc
      _ ≤ A*(25*q^(7/2:ℝ)) := est.trans (mul_le_mul_of_nonneg_right cap (by positivity))
      _ ≤ _ := by
        rw [←mul_assoc,mul_comm A]
        exact mul_le_mul_of_nonneg_left pow_le (by linarith)

end DimensionGrowth.SixRegularPencil

namespace DimensionGrowth.SixRegular
open SixRegularPencil
variable {k : Type} [Field k] [Fintype k]

def ordinaryResidual (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8)
    (E : Set (Vec (Alg k) 8)) : ℂ :=
  singularPiece ψ F P h w+regularScalesPiece ψ F P h w
    (((univ.filter (·≠(0:k))) \ constantScalars F P h w) \ exceptionalScalars F P h w E)

private theorem splitExceptional (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8)
    (E : Set (Vec (Alg k) 8)) :
    nonconstantResidual ψ F P h w=regularScalesPiece ψ F P h w (exceptionalScalars F P h w E)+
      ordinaryResidual ψ F P h w E := by
  have sub : exceptionalScalars F P h w E⊆(univ.filter (·≠(0:k))) \ constantScalars F P h w := by
    intro u hu
    have cond := (mem_filter.mp hu).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,cond.1⟩,cond.2.1⟩
  rw [ordinaryResidual,nonconstantResidual,add_left_comm]
  apply congrArg (singularPiece ψ F P h w+·)
  unfold regularScalesPiece
  rw [←mul_add, add_comm (∑ _ ∈ exceptionalScalars F P h w E, _), sum_sdiff sub]

/-- The remaining local input may discard all nonconstant scales at which
κ vanishes and the translated frequency is in the given proper closed set. -/
def ordinaryResidualRows : Prop :=
  ∃ (b d p₀ : ℕ) (C : ℝ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k 8) (P : Pencil k 6),
    p₀<ringChar k → geoForm 3 F → effective F=8 → P.regular → P.minRank 3 →
    (∀ t,t≠0 → 3≤(MovingEightPair.geometricMember P t).rank) →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∃ E : Set (Vec (Alg k) 8),algebraicSet E ∧ E≠Set.univ ∧ complexity E b ∧
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=8) (fun z ↦ if front z=0 then 0 else
        ordinaryResidual ψ F P (front z) (back z) E) C d

theorem nonconstantResidualRows_of_ordinary (remaining : ordinaryResidualRows) : nonconstantResidualRows := by
  obtain ⟨b,d,p,C,nc,rest⟩ := remaining
  obtain ⟨b',A,na,exceptional⟩ := exceptionalScales_fitsFifth b
  refine ⟨b'+d,max 3 p,A+C,add_nonneg na nc,?_⟩
  intro k _ _ F P large geo eff reg low rank model ψ nt
  have ch : 3<ringChar k := (le_max_left ..).trans_lt large
  have nz (m : ℕ) (pos : 0<m) (small : m≤3) : (m:k)≠0 := fun zero ↦
    (small.trans_lt ch).not_ge (Nat.le_of_dvd pos ((ringChar.spec k m).mp zero))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  obtain ⟨E,closed,proper,complex,ordinary⟩ := rest k F P ((le_max_right ..).trans_lt large) geo eff reg low rank model
  let part (z : Vec k 16) := regularScalesPiece ψ F P (front (n:=8) z) (back (m:=8) z)
    (exceptionalScalars F P (front (n:=8) z) (back (m:=8) z) E)
  have first := exceptional k F P geo reg model E closed proper complex ψ nt (by omega)
  have trimmed : fitsFifth (n:=8) (fun z ↦ if front (m:=8) (n:=8) z=0 then 0 else part z) A b' :=
    first.of_norm_le (fun z ↦ by split_ifs <;> simp [part])
  apply (fitsFifth_add na nc trimmed (ordinary ψ nt)).of_norm_le
  intro z
  by_cases dead : front (m:=8) (n:=8) z=0
  · simp [dead]
  · simp only [dead,ite_false]
    exact (congrArg norm (splitExceptional ψ F P (front z) (back z) E)).le

end DimensionGrowth.SixRegular
