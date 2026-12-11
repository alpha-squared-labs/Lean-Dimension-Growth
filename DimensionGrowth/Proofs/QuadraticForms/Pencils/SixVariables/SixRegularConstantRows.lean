/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularMaskedConic
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularTopResidue
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports

/-! The part of the original two-endpoint regular-centre transform for
which the geometric phase is constant already satisfies the fifth-scale
budget. The exceptional chart is fixed before the character is chosen. -/
@[expose] public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixRegularPencil
open SixRegular (geometricPencil constantPhaseScales)
variable {k : Type} [Field k] [Fintype k]

def constantScalars (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) : Finset k :=
  let ι := algebraMap k (Alg k)
  univ.filter fun U ↦ U≠0 ∧ ι U∈constantPhaseScales (geometricPencil P) (geometric F) (extendVec ι h) (extendVec ι w)

def regularScalesPiece (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) (D : Finset k) : ℂ :=
  (Fintype.card k:ℂ)⁻¹^2 * ∑ U ∈ D,∑ ρ ∈ quadricZeroCentreRatios k,regularPair ψ F P h w (U/(ρ*(1-ρ))) ρ

def constantPiece (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) : ℂ :=
  regularScalesPiece ψ F P h w (constantScalars F P h w)

/-- Subtracting the constant-phase scalars leaves the original endpoints
and precisely the nonconstant nonzero scalars. -/
theorem maskedRegularPiece_split (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) :
    maskedRegularPiece ψ F P h w=constantPiece ψ F P h w+
      regularScalesPiece ψ F P h w ((univ.filter (·≠(0:k))) \ constantScalars F P h w) := by
  rw [maskedRegularPiece_eq_ratios,constantPiece,regularScalesPiece,regularScalesPiece,←mul_add]
  apply congrArg (_*·)
  symm
  rw [add_comm]
  apply Finset.sum_sdiff
  intro U hu; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.1⟩

private theorem scales_bound [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 6)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (h w : Vec k 8) (D : Finset k) (valid : ∀ U∈D,U≠0) :
    ‖regularScalesPiece ψ F P h w D‖≤(D.card:ℝ)*residueSize k^4 := by
  let q := residueSize k
  have pos : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have each (U : k) (nu : U≠0) (ρ : k) (hr : ρ∈quadricZeroCentreRatios k) :
      ‖regularPair ψ F P h w (U/(ρ*(1-ρ))) ρ‖≤q^5 := by
    obtain ⟨nr,no⟩ := (mem_filter.mp hr).2
    have nz := div_ne_zero nu (mul_ne_zero nr (sub_ne_zero.mpr no.symm))
    rw [regularPair_formula ψ nt odd hom P model h w _ ρ nz,norm_mul,AddChar.norm_apply,one_mul]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _t : Vec k 2,q^3 := sum_le_sum fun t _ ↦ by
        split_ifs with on
        · simp [completed,gauss_norm ψ nt odd P on.1,q]
        · simpa using (pow_nonneg pos.le 3)
      _ = q^5 := by simp [q,residueSize,Fintype.card_pi,nsmul_eq_mul]; ring
  have rat : ((quadricZeroCentreRatios k).card:ℝ)≤q := Nat.cast_le.mpr (quadricZeroCentreRatios k).card_le_univ
  have slice (U : k) (hu : U∈D) : ‖∑ ρ ∈ quadricZeroCentreRatios k,regularPair ψ F P h w (U/(ρ*(1-ρ))) ρ‖≤q*q^5 := by
    apply (norm_sum_le ..).trans
    exact ((sum_le_sum fun r hr ↦ each U (valid U hu) r hr).trans (by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right rat (pow_nonneg pos.le 5)))
  rw [regularScalesPiece,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum slice)) (sq_nonneg _)).trans
  rw [sum_const,nsmul_eq_mul]
  change q⁻¹^2*((D.card:ℝ)*(q*q^5))≤D.card*q^4
  field_simp [pos.ne']
  rfl

theorem constantPiece_fitsFifth [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)] [NeZero (3:Alg k)]
    (F : Poly k 8) (P : Pencil k 6) (hom : F.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (reg : P.regular) (rank : ∀ s,s≠0 → 3≤(MovingEightPair.geometricMember P s).rank)
    (q8 : 8≤Fintype.card k) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) :
    fitsFifth (n:=8) (fun z ↦ constantPiece ψ F P (front z) (back z)) 2 96 := by
  obtain ⟨t,u,_,_,S,complex,dim,_,outside⟩ := SixRegular.regularTop_residueSupport P hom model reg rank univ (by simpa using q8)
  let row : Fin 2 → ℝ × ℕ := ![(4,0),(5,6)]
  let sets : Fin 2 → Set (Vec (Alg k) 16) := ![Set.univ,S]
  apply fitsFifth_of_finiteSupports (b:=23) row sets
  · intro i; fin_cases i <;> norm_num [row]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · let whole : Chart (Alg k) 16 := ⟨[],[]⟩
      exact ⟨by decide,[whole],by simp,by simp [whole,Chart.bounded],by simp [sets,whole,Chart.carrier]⟩
    · exact complex
  · intro i; fin_cases i
    · exact Or.inr ⟨by decide,by simp [row,sets,affineDim_univ]⟩
    · exact dim
  intro z
  let h : Vec k 8 := front z
  let w : Vec k 8 := back z
  let D := constantScalars F P h w
  let q := residueSize k
  have pos : 0≤q := Nat.cast_nonneg _
  have bound := scales_bound ψ nt odd hom P model h w D (fun _ hu ↦ (mem_filter.mp hu).2.1)
  by_cases on : geomGrid S z
  · refine ⟨1,on,?_⟩
    change ‖regularScalesPiece ψ F P h w D‖≤2*q^(5:ℝ)
    rw [Real.rpow_ofNat]
    have card : (D.card:ℝ)≤q := Nat.cast_le.mpr D.card_le_univ
    apply bound.trans ((mul_le_mul_of_nonneg_right card (pow_nonneg pos 4)).trans ?_)
    nlinarith [pow_nonneg pos 5]
  · refine ⟨0,Set.mem_univ _,?_⟩
    have rare := outside h w (by rwa [show Fin.append h w=z from Fin.append_castAdd_natAdd])
    let ι := algebraMap k (Alg k)
    have inc : ι '' (D : Set k) ⊆ constantPhaseScales (geometricPencil P) (geometric F) (extendVec ι h) (extendVec ι w) := by
      rintro _ ⟨a,ha,rfl⟩; exact (mem_filter.mp ha).2.2
    have cap := (Set.encard_mono inc).trans rare
    rw [ι.injective.injOn.encard_image,Set.encard_coe_eq_coe_finsetCard] at cap
    have two : D.card≤2 := by exact_mod_cast cap
    change ‖regularScalesPiece ψ F P h w D‖≤2*q^(4:ℝ)
    rw [Real.rpow_ofNat]
    exact bound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast two) (pow_nonneg pos 4))

end DimensionGrowth.SixRegularPencil
