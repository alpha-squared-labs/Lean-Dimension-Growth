/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRegularCentre
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundPencil
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilCommonRadicalOutput
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRegularCentre
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen

/-! The fixed pair and its uniform Gaussian upper bound before projecting
the two endpoint scalars at tangent rank six and width seven. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
open DimensionGrowth.Pencil
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] [Fintype k]

@[expose] def rankSixPair (ψ : AddChar k ℂ) (F : Poly k 9) (P : Pencil k 7) (h w : Vec k 9) (s : Vec k 2) :=
  if s 0*s 1*(s 0+s 1)≠0 then phaseSum ψ
    {x | appendMask P.regularRadicalMask h x ∧ regularDirection P (back (m:=7) (x+(s 1/(s 0+s 1)) • h))}
    (fun x ↦ s 0*eval x F+s 1*eval (x+h) F+dot w x) else 0

theorem rankSixPair_average (ψ : AddChar k ℂ) (F : Poly k 9) (P : Pencil k 7) (h w : Vec k 9) :
    regularPart ψ F P h w=scalarPlaneAverage (rankSixPair ψ F P h w) := by
  unfold regularPart scalarPiece scalarPlaneAverage
  rw [←(finTwoArrowEquiv k).symm.sum_comp,Fintype.sum_prod_type]
  apply congrArg (_*·)
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  by_cases ok : a*b*(a+b)≠0 <;> simp [rankSixPair,finTwoArrowEquiv,ok,phaseSum]

theorem rankSixPair_bound [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    {F : Poly k 9} (hom : F.IsHomogeneous 3) (P : Pencil k 7)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (width : 6+finrank k P.commonRadical=7) (h w : Vec k 9) (s : Vec k 2) :
    ‖rankSixPair ψ F P h w s‖≤2*residueSize k^(5:ℝ) := by
  have qp : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  unfold rankSixPair
  split_ifs with on
  swap
  · exact norm_zero.trans_le (mul_nonneg (by norm_num) (Real.rpow_nonneg qp.le _))
  have den := (mul_ne_zero_iff.mp on).2
  rw [←regularDirection_mask P,normalCentre_fixedPair ψ hom (regularDirection P) (regularDirection P) h w _ _ den,
    norm_mul,AddChar.norm_apply,one_mul]
  apply (tangentPlane_bound ψ nt odd P model width den _ _ _ _).trans
  have cap (v : Vec k 7) : ((compatibleCentres P (s 0+s 1) v).card:ℝ)≤2*residueSize k := by
    change _≤2*(Fintype.card k:ℝ)
    exact_mod_cast compatibleCentres_card_le P den v
  apply (mul_le_mul_of_nonneg_right (cap _) (Real.rpow_nonneg qp.le _)).trans_eq
  norm_num only [Nat.cast_ofNat,show (7:ℝ)-6/2=4 by norm_num,Real.rpow_ofNat]
  ring

/-- Full effectiveness supplies the active radical output for the actual
normal open in the original residue field. -/
theorem rankSix_open [NeZero (2:k)] [NeZero (3:k)] {F : Poly k 9}
    (hom : F.IsHomogeneous 3) (full : effective F=9) (P : Pencil k 7)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (width : 6+finrank k P.commonRadical=7) (peak : ∃ t : Vec k 2,(P.matrix t).rank=6) :
    ∃ (H : Submodule (Alg k) (Vec (Alg k) 2)) (O : Set (Vec (Alg k) 2)),
      admissibleOpen H O 11 ∧ ∀ t : Vec k 2,geomGrid O t ↔ regularDirection P t := by
  let E := splitEndpointCoordinates k 7 2
  have frame : P.hasModel F := ⟨E.toLinearMap,E.surjective,fun x ↦ by
    have h := model (E x).1 (E x).2
    change eval (E.symm (E x)) F=_ at h
    rwa [E.symm_apply_apply] at h⟩
  have ind := P.commonRadical_output_ne_zero_of_translations (fun v ↦ vertex_of_cubic_translations hom v) full frame
  obtain ⟨a,ha,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (by omega : 1≤finrank k P.commonRadical))
  obtain ⟨H,O,adm,grid⟩ := normalMask P (by decide : 0<6) width peak ⟨a,ha,ind a ha na⟩
  exact ⟨H,O,adm,fun t ↦ by simpa only [regularDirection,output_eval] using grid t⟩

end DimensionGrowth.RegularRadical
