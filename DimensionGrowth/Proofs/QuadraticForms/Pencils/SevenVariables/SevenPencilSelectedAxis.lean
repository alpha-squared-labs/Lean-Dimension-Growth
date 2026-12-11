/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRankTwoHyperplaneCentre
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericCentre

/-! With active radical output at all retained endpoints, the zero
barycentre and the punctured anisotropic axis use the same radial mask. -/
public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.Pencil
open MovingRadical RegularRadical MaskedRay

theorem sevenSelected_axisRows : ∃ K B : ℕ,
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],3≤Fintype.card k →
    ∀ (P : Pencil k 7) (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    P.M₁.rank=2 → radicalRestriction P.M₁ (fun i ↦ eval ![0,1] (P.b i))≠0 →
    ∀ (M : EndpointOpen k),(∀ t,M.test t → t 0≠0 ∧ regularDirection P t) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (n:=9) (fun z ↦ if front z=0 then 0 else
      genericPart ψ F M.test (fun t ↦ t 0=0) (front z) (back z)) K B := by
  obtain ⟨K,b,zero⟩ := pencilZeroCentre_rankOrActive 7 (by decide)
  obtain ⟨j,axis⟩ := pencilRankTwo_markedRay 7 (by decide)
  refine ⟨K+2,b+j,?_⟩
  intro k _ _ _ _ card P F hom full model rank twist M active ψ nt
  have radial (c : k) (nc : c≠0) (t) := M.smul t nc
  have first := zero k card P F hom model M.test radial (fun t ht ↦ Or.inr (active t ht).2.2) ψ nt
  have second := axis k card P F hom full model rank twist M.test radial (fun t ht ↦ (active t ht).1) ψ nt
  have both := fitsFifth_add (Nat.cast_nonneg K) (by norm_num : (0:ℝ)≤2) first second
  rw [Nat.cast_add,Nat.cast_ofNat]
  apply both.of_norm_le
  intro z
  by_cases no : front (m:=9) (n:=9) z=0
  · simp only [no,ite_true,norm_zero];exact norm_nonneg _
  simp only [no,ite_false]
  exact (congrArg norm (pencil_hyperplaneCentre_split ψ F M.test (front z) (back z))).le

theorem sevenSelected_joinOffAxis {k : Type} [Field k] [Fintype k] (F : Poly k 9) (M : EndpointOpen k)
    (ψ : AddChar k ℂ) {A C : ℝ} {b j : ℕ} (na : 0≤A) (nc : 0≤C)
    (axis : fitsFifth (n:=9) (fun z ↦ if front z=0 then 0 else
      genericPart ψ F M.test (fun t ↦ t 0=0) (front z) (back z)) A b)
    (off : fitsFifth (n:=9) (fun z ↦ if front z=0 then 0 else
      genericPart ψ F M.test (fun t ↦ t 0≠0) (front z) (back z)) C j) :
    fitsFifth (n:=9) (fun z ↦ if front z=0 then 0 else scalarPiece ψ F M.mask
      (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) (A+C) (b+j) := by
  apply (fitsFifth_add na nc axis off).of_norm_le
  intro z
  by_cases zero : front (m:=9) (n:=9) z=0
  · simp [zero]
  simp only [zero,ite_false]
  apply le_of_eq
  apply congrArg norm
  simp only [genericPart,scalarPiece,phaseSum,←mul_add,←Finset.sum_add_distrib,EndpointOpen.mask]
  apply congrArg (_*·)
  apply Finset.sum_congr rfl;intro a _
  apply Finset.sum_congr rfl;intro b _
  apply Finset.sum_congr rfl;intro x _
  by_cases axis : back (m:=7) (n:=2) (x+(b/(a+b)) • front z) 0=0 <;> simp [axis]

end DimensionGrowth.Pencil
