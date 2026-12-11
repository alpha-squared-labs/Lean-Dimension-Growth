/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRegularCentre
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilZeroCentreStationary
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentCurveSections
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! In radical dimension three the outputs are all binary quadrics.
The determinant of the three corresponding original frequencies tests
whether more than one scalar scale can contribute. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
open DimensionGrowth.Pencil.ZeroCentre
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] {N : ℕ}

@[expose] def veronese (t : Vec k 2) : Vec k 3 := ![t 0^2,t 0*t 1,t 1^2]
@[expose] def disc (w : Vec k 3) : k := w 0*w 2 - w 1^2

structure VeroneseFrame (P : Pencil k N) where
  axes : Fin 3 → P.commonRadical
  values : ∀ t : Vec k 2,∀ i,eval t (radicalOutput P (axes i))=veronese t i

/-- A full-effective cubic has a basis of the fixed radical giving the
three monomials in the original two normal coordinates. -/
theorem veroneseFrame [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (P : Pencil k N) {F : Poly k (N+2)}
    (hom : F.IsHomogeneous 3) (full : effective F=N+2) (three : finrank k P.commonRadical=3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) :
    Nonempty (VeroneseFrame P) := by
  let E := splitEndpointCoordinates k N 2
  have frame : P.hasModel F := ⟨E.toLinearMap,E.surjective,fun x ↦ by
    have h := model (E x).1 (E x).2
    change eval (E.symm (E x)) F=_ at h
    rwa [E.symm_apply_apply] at h⟩
  have ind := P.commonRadical_output_ne_zero_of_translations (fun v ↦ vertex_of_cubic_translations hom v) full frame
  let W := homogeneousSubmodule (Fin 2) k 2
  let L := (Fintype.linearCombination k (fun i : Fin N ↦ (⟨P.b i,P.bquad i⟩ : W))).comp P.commonRadical.subtype
  have read (a : P.commonRadical) : (L a : Poly k 2)=radicalOutput P a := by
    simp only [L,LinearMap.comp_apply,Submodule.subtype_apply,Fintype.linearCombination_apply,
      Submodule.coe_sum,Submodule.coe_smul_of_tower,radicalOutput]
  have injective : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro a ha
    apply Subtype.ext
    by_contra ne
    exact ind a a.property ne ((read a).symm.trans (congrArg Subtype.val (LinearMap.mem_ker.mp ha)))
  have dims : finrank k P.commonRadical=finrank k W := by
    rw [three,show W=homogeneousSubmodule (Fin 2) k 2 from rfl,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
      Fintype.card_fin,Nat.multichoose_eq]
    decide
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp injective
  let X₀ : Poly k 2 := X 0
  let X₁ : Poly k 2 := X 1
  let Q : Fin 3 → W := ![⟨X₀^2,by change (X₀^2).IsHomogeneous 2; simpa [X₀] using (isHomogeneous_X k (0:Fin 2)).pow 2⟩,
    ⟨X₀*X₁,(isHomogeneous_X k (0:Fin 2)).mul (isHomogeneous_X k (1:Fin 2))⟩,
    ⟨X₁^2,by change (X₁^2).IsHomogeneous 2; simpa [X₁] using (isHomogeneous_X k (1:Fin 2)).pow 2⟩]
  choose a ha using fun i ↦ onto (Q i)
  refine ⟨⟨a,fun t i ↦ ?_⟩⟩
  rw [←read,ha]
  fin_cases i <;> simp [Q,X₀,X₁,veronese]

@[expose] def VeroneseFrame.frequency {P : Pencil k N} (V : VeroneseFrame P) (v : Vec k N) : Vec k 3 :=
  fun i ↦ dot v (V.axes i)

private theorem frequency_gradient [NeZero (2:k)] [NeZero (3:k)] (P : Pencil k N) (V : VeroneseFrame P)
    {F : Poly k (N+2)} (hom : F.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (h : Vec k (N+2)) :
    V.frequency (front (m:=N) (n:=2) (gradientAt F h))=veronese (back (m:=N) h) := by
  let p := back (m:=N) (n:=2) h
  let d := front (m:=N) (n:=2) h
  have sym : (P.matrix p).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  ext i
  have kill : (P.matrix p) *ᵥ (V.axes i)=0 :=
    (iInf_le (fun t : Vec k 2 ↦ (P.matrix t).mulVecLin.ker) p) (V.axes i).property
  have van : ((P.matrix p) *ᵥ d) ⬝ᵥ (V.axes i)=0 := by
    rw [dotProduct_comm,sym.dotProduct_mulVec_comm,kill,dotProduct_zero]
  rw [←V.values,output_eval]
  change front (m:=N) (n:=2) (gradientAt F h) ⬝ᵥ (V.axes i)=_
  rw [tangentGradient P hom model h]
  change (((2:k) • ((P.matrix p) *ᵥ d)+(fun i ↦ eval p (P.b i))) ⬝ᵥ (V.axes i))=_
  rw [add_dotProduct,smul_dotProduct,van,smul_zero,zero_add]
  rfl

/-- Outside the Veronese cone in the three actual frequencies, two
compatible scalar pairs have the same scale. -/
theorem VeroneseFrame.uniqueScale [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    {P : Pencil k N} (V : VeroneseFrame P) {F : Poly k (N+2)} (hom : F.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (h : Vec k (N+2)) (v : Vec k N) (outside : disc (V.frequency v)≠0)
    {u u' σ σ' : k} (one : (compatibleCentres P σ (v+u • front (m:=N) (n:=2) (gradientAt F h))).Nonempty)
    (two : (compatibleCentres P σ' (v+u' • front (m:=N) (n:=2) (gradientAt F h))).Nonempty) : u=u' := by
  let w := V.frequency v
  let p := back (m:=N) (n:=2) h
  let D := front (m:=N) (n:=2) (gradientAt F h)
  let l := w 0*p 1^2+w 2*p 0^2-2*w 1*(p 0*p 1)
  have eq (U s : k) (ok : (compatibleCentres P s (v+U • D)).Nonempty) : disc w+U*l=0 := by
    obtain ⟨t,atT⟩ := ok
    have valid := (Finset.mem_filter.mp atT).2.2
    have coeff (i : Fin 3) : s*veronese t i+w i+U*veronese p i=0 := by
      have val := valid (V.axes i) (V.axes i).property
      rw [V.values] at val
      change s*veronese t i+(v+U • D) ⬝ᵥ (V.axes i)=0 at val
      rw [add_dotProduct,smul_dotProduct,smul_eq_mul] at val
      have deriv := congrFun (frequency_gradient P V hom model h) i
      change D ⬝ᵥ (V.axes i)=veronese p i at deriv
      rw [deriv] at val
      change s*veronese t i+v ⬝ᵥ (V.axes i)+U*veronese p i=0
      linear_combination val
    have c0 := coeff 0
    have c1 := coeff 1
    have c2 := coeff 2
    simp [veronese] at c0 c1 c2
    dsimp only [disc,l]
    linear_combination (w 2+U*p 1^2)*c0 + (-w 1-U*(p 0*p 1)+s*(t 0*t 1))*c1 - s*t 0^2*c2
  have e1 := eq u σ one
  have e2 := eq u' σ' two
  have nl : l≠0 := fun z ↦ outside (by simpa [z,w] using e1)
  apply mul_right_cancel₀ nl
  linear_combination e1-e2

end DimensionGrowth.RegularRadical
