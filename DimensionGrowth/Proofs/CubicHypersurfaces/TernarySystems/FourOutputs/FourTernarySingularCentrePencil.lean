/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernaryRegularCentreLines
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBaseFreeCoordinates
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.TernaryCentreCongruence

/-! A ternary symmetric pencil entirely in the determinant cubic, with
no nonzero rank-one member, vanishes on a fixed binary block after one
congruence. The argument keeps both original pencil generators. -/
public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

theorem fourTernary_singularCentre_block (L : Vec k 6 →ₗ[k] Vec k 4) (two : finrank k L.ker=2)
    (lower : ∀ c∈L.ker,c≠0 → 2≤(sixTernarySymmetric c).rank)
    (sing : ∀ c∈L.ker,(sixTernarySymmetric c).det=0) :
    ∃ (P : Mat k 3) (i : Fin 3),IsUnit P ∧ i≠2 ∧ ∀ c∈L.ker,
      let D:=P*sixTernarySymmetric c*Pᵀ
      D i i=0 ∧ D i 2=0 ∧ D 2 2=0 := by
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (two ▸ (by decide : 1≤2)))
  obtain ⟨v,hv,off,coords⟩ := fourTernary_pencilBasis L.ker two u hu nu
  obtain ⟨P,a,κ,unit,na,normal⟩ := ternaryCentre_normalMatrix (by norm_num : (2:k)≠0) (sixTernarySymmetric u)
    (symmetricEntries_symm u) (lower u hu nu)
  have singular : (sixTernarySymmetric u).rank≠3 := by
    intro full
    have sur := (Matrix.mulVec_surjective_iff_rank_eq_card (M:=sixTernarySymmetric u)).mpr full
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp sur)).ne_zero (sing u hu)
  have zero : κ=0 := by by_contra bad;exact singular ((ternaryCentre_fullRank_iff _ _ _ _ unit na normal).mp bad)
  subst κ
  let J := centreCongruence P
  let B := J v
  let C := ternaryCentreMatrix (0:k)
  have norm : J u=a • C := normal
  have sym : B.IsSymm := by
    change (P*sixTernarySymmetric v*Pᵀ)ᵀ=P*sixTernarySymmetric v*Pᵀ
    simp only [transpose_mul,transpose_transpose,(symmetricEntries_symm v).eq,Matrix.mul_assoc]
  have b10 : B 1 0=B 0 1 := sym.apply 0 1
  have b20 : B 2 0=B 0 2 := sym.apply 0 2
  have b21 : B 2 1=B 1 2 := sym.apply 1 2
  let c (s : k) := v+(s/a) • u
  have mem (s) : c s∈L.ker := L.ker.add_mem hv (L.ker.smul_mem _ hu)
  have nc (s) : c s≠0 := by
    intro eq
    apply off
    exact Submodule.mem_span_singleton.mpr ⟨-(s/a),by rw [neg_smul,←eq_neg_of_add_eq_zero_left (show v+(s/a) • u=0 from eq)]⟩
  have pencil (s) : J (c s)=B+s • C := by
    rw [show c s=v+(s/a) • u from rfl,map_add,map_smul,norm,smul_smul,div_mul_cancel₀ _ na]
  have poly (s : k) : (B+s • C).det=0 := by
    rw [←pencil]
    change (P*sixTernarySymmetric (c s)*Pᵀ).det=0
    rw [det_mul,det_mul,sing _ (mem s),mul_zero,zero_mul]
  have det (s : k) : B 0 0*B 1 1*B 2 2+2*(B 0 1+s)*B 0 2*B 1 2-
      B 0 0*B 1 2^2-B 1 1*B 0 2^2-(B 0 1+s)^2*B 2 2=0 := by
    have h := poly s
    simp [det_fin_three,C,ternaryCentreMatrix,b10,b20,b21] at h
    linear_combination h
  have last : B 2 2=0 := by linear_combination (det 0)-((det 1)+(det (-1)))/2
  have mixed : B 0 2*B 1 2=0 := by
    have f := det 1
    have g := det 0
    rw [last] at f g
    linear_combination (f-g)/2
  have boundary := det 0
  rw [last] at boundary
  have someEntry : ¬(B 0 2=0 ∧ B 1 2=0) := by
    rintro ⟨h0,h1⟩
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (B 0 0) (by decide : 0<2)
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (B 1 1) (by decide : 0<2)
    let s:=r*t-B 0 1
    let w : Vec k 3 := ![r,t,0]
    have matrix : B+s • C=vecMulVec w w := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [C,ternaryCentreMatrix,s,w,vecMulVec,b10,b20,b21,last,h0,h1,←hr,←ht,pow_two]
      ring
    have low := rank_vecMulVec_le w w
    rw [←matrix,←pencil] at low
    have pu := (Matrix.isUnit_iff_isUnit_det _).mp unit
    change (P*sixTernarySymmetric (c s)*Pᵀ).rank≤1 at low
    rw [rank_mul_eq_left_of_isUnit_det _ _ (by rwa [det_transpose]),rank_mul_eq_right_of_isUnit_det _ _ pu] at low
    exact (by omega : ¬2≤1) ((lower _ (mem s) (nc s)).trans low)
  obtain ⟨i,ni,diag,edge⟩ : ∃ i : Fin 3,i≠2 ∧ B i i=0 ∧ B i 2=0 := by
    rcases mul_eq_zero.mp mixed with h|h
    · have other : B 1 2≠0 := fun g ↦ someEntry ⟨h,g⟩
      have prod : B 0 0*(B 1 2)^2=0 := by rw [h] at boundary;linear_combination -boundary
      exact ⟨0,by decide,(mul_eq_zero.mp prod).resolve_right (pow_ne_zero _ other),h⟩
    have other : B 0 2≠0 := fun g ↦ someEntry ⟨g,h⟩
    have prod : B 1 1*(B 0 2)^2=0 := by rw [h] at boundary;linear_combination -boundary
    exact ⟨1,by decide,(mul_eq_zero.mp prod).resolve_right (pow_ne_zero _ other),h⟩
  refine ⟨P,i,unit,ni,fun x hx ↦ ?_⟩
  obtain ⟨b,d,eq⟩ := coords x hx
  change J x i i=0 ∧ J x i 2=0 ∧ J x 2 2=0
  have eqJ : J x=b • (a • C)+d • B := by rw [eq,map_add,map_smul,map_smul,norm]
  rw [eqJ]
  have dc : C i i=0 := by fin_cases i <;> rfl
  have ec : C i 2=0 := by fin_cases i <;> rfl
  simp [dc,ec,diag,edge,last,show C 2 2=0 from rfl]

end DimensionGrowth
