/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalResidueGeometry
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalOriginalHeight

/-! After the arithmetic and endpoint geometry of the count for pencils regular modulo the common
radical, the remaining inputs are the two scalar row estimates over the residue field, on the
original grid with its polynomial split quotient. -/

public noncomputable section
open Matrix Module MvPolynomial NumberField
open scoped Classical
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.RegularRadical

@[expose] def localScalarRows (n N : ℕ) : Prop :=
  ∃ b C p : ℕ,n+(2+(N+2)+1)≤b ∧
    ∀ (k : Type) [Field k] [Fintype k],p<ringChar k → N<ringChar k →
    ∀ (G : Poly k n),geoForm 3 G → effective G=N+2 →
    ∀ (m : ℕ),4≤m → m<N → N≤m+3 →
    ∀ (P : Pencil k N) (F : Poly k (N+2))
      (L : Vec k n →ₗ[k] Vec k (N+2)) (R : Vec k (N+2) →ₗ[k] Vec k n),
      m+finrank k P.commonRadical=N →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      (∀ y,L (R y)=y) → G=linearPullback L F →
      (∃ t : Vec k 2,t≠0 ∧ (P.matrix t).rank=m ∧ (P.matrix t).mulVecLin.ker=P.commonRadical) →
      (∀ t : Vec (Alg k) 2,t≠0 → 3≤(geometricMember P t).rank) →
    ∀ (H : Submodule (Alg k) (Vec (Alg k) n)) (O : Set (Vec (Alg k) n)),
      admissibleOpen H O b → {x | geomGrid O x}=L ⁻¹' P.regularRadicalMask →
      codimAtLeast {h | (hessian (geometric G) h).rank≤2} 5 →
    ∀ ψ : AddChar k ℂ,ψ≠1 →
      fitsFifth (fun z ↦ if front z∈vertex G then 0 else scalarPiece ψ G {x | geomGrid O x}
        (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b ∧
      fitsFifth (fun z ↦ if front z∈vertex G then 0 else scalarPiece ψ G Set.univ
        (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) 2 b

/-- Both local scalar estimates supply the missing uniform arithmetic
certificate over each number field. -/
theorem residueCertificate_of_scalarRows (K : Type) [Field K] [NumberField K] (n N : ℕ)
    (five : 5≤N) (rows : localScalarRows n N) : residueCertificate K n N := by
  obtain ⟨b,C,p,large,table⟩ := rows
  obtain ⟨d,geometry⟩ := residueGeometryCertificate K n N five
  refine ⟨b,C,max p N,d,?_⟩
  intro F T big _ width g geo model
  obtain ⟨m,z,four,active,small,nz,sz,good⟩ := geometry F T big width geo model
  refine ⟨z,nz,sz,?_⟩
  intro k _ _ ρ char valid
  have cp := (le_max_left p N).trans_lt char
  have cn := (le_max_right p N).trans_lt char
  obtain ⟨gg,eff,P,F₀,L,R,dim,form,split,eq,reg,ranks,H,O,adm,mask,low⟩ := good k ρ cn valid
  obtain ⟨complex,V,mark,len,hyp,openSet,stable⟩ := adm
  have ab : admissibleOpen H O b := ⟨complex.enlarge large,V,mark,len.trans large,hyp,openSet,stable⟩
  exact ⟨m,four,active,small,P,F₀,L,R,dim,form,split,eq,H,O,ab,mask,low,
    table k cp cn _ gg eff m four active small P F₀ L R dim form split eq reg ranks H O ab mask low⟩

/-- The two finite-field scalar rows at each applicable width suffice
for the original `Claim.largeRegularModuloRadical` count in both height ranges. -/
theorem largeRegularModuloRadical_of_scalarRows (ordinary : Claim.largeRegularPencil)
    (seven : Claim.cubicSevenfolds)
    (rows : ∀ n N : ℕ,10≤n → 7≤N → N+2≤n → localScalarRows n N) : Claim.largeRegularModuloRadical :=
  largeRegularModuloRadical_of_residueCertificates ordinary seven (fun K _ _ n N ten width fit ↦
    residueCertificate_of_scalarRows K n N (by omega) (rows n N ten width fit))

end DimensionGrowth.RegularRadical
