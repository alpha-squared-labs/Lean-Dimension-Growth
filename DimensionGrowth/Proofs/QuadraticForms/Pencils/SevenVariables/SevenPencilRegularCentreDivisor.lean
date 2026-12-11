/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilOffAxisPartition
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilRadicalSpan

/-! An exact residue-field divisor for off-axis regular centres of a pencil.
Only the exceptional directions rational over the given field enter the product. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.Pencil
open RegularRadical
variable {k : Type} [Field k] [Fintype k] {N m : ℕ}

theorem offAxis_regularCentreDivisor (P : Pencil k N) (width : m+finrank k P.commonRadical=N)
    (peak : ∃ t : Vec k 2,(P.matrix t).rank=m) (active : ∃ a∈P.commonRadical,radicalOutput P a≠0) :
    ∃ (d : ℕ) (D : Poly k 2),0<d ∧ d≤m+3 ∧ D.IsHomogeneous d ∧ D≠0 ∧
      ∀ t : Vec k 2,eval t D≠0 ↔ t 0≠0 ∧ regularDirection P t := by
  let S := pencilOffAxisRays P
  let L (γ : Point k 2) : Poly k 2 := MvPolynomial.C (γ.rep 0)*X 1-MvPolynomial.C (γ.rep 1)*X 0
  have value (t : Vec k 2) (γ : Point k 2) : eval t (L γ)=γ.rep 0*t 1-γ.rep 1*t 0 := by simp [L]
  have linear (γ : Point k 2) : (L γ).IsHomogeneous 1 :=
    ((isHomogeneous_X k _).C_mul _).sub ((isHomogeneous_X k _).C_mul _)
  have prodHom : (∏ γ∈S,L γ).IsHomogeneous S.card := by
    simpa using IsHomogeneous.prod S L (fun _ ↦ 1) (fun γ _ ↦ linear γ)
  have nz (γ : Point k 2) (hγ : γ∈S) : L γ≠0 := by
    have off : γ.rep 0≠0 := (mem_filter.mp hγ).2
    intro zero
    apply off
    simpa [zero] using (value ![0,1] γ).symm
  have cap : S.card≤m+2 := (card_filter_le ..).trans (deletedDirections_card P width peak active)
  refine ⟨1+S.card,X 0*(∏ γ∈S,L γ),by omega,by omega,(isHomogeneous_X k _).mul prodHom,
    mul_ne_zero (X_ne_zero _) (prod_ne_zero_iff.mpr nz),?_⟩
  intro t
  simp only [map_mul,eval_X,map_prod,mul_ne_zero_iff,prod_ne_zero_iff,value]
  apply and_congr_right
  intro off
  have nt : t≠0 := fun zero ↦ off (by simp [zero])
  constructor
  · intro avoid
    by_contra bad
    let γ := Projectivization.mk k t nt
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep k t nt
    change (a:k) • t=γ.rep at rep
    have hit : γ∈S := mem_filter.mpr ⟨(mem_deletedDirections P γ).mpr (by
      rw [←rep,regularDirection_smul P t a.ne_zero];exact bad),by
      rw [←rep,Pi.smul_apply,smul_eq_mul];exact mul_ne_zero a.ne_zero off⟩
    apply avoid γ hit
    rw [←rep]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  · intro regular γ inS vanishes
    obtain ⟨c,nc,eq⟩ := binaryProportional γ.rep_ne_zero nt vanishes
    have bad := (mem_deletedDirections P γ).mp (mem_filter.mp inS).1
    exact bad ((regularDirection_smul P γ.rep nc).mp (eq ▸ regular))

end DimensionGrowth.Pencil
