/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalOppositeRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalScalarRows
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreRankTwo

/-! The remaining fifth-scale input in the count for pencils regular modulo the common radical is
the ordinary scalar piece with both endpoints in the actual regular-radical mask. -/

public noncomputable section
open Matrix Module MvPolynomial NumberField
open scoped Classical
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.RegularRadical

/-- The nonopposite part of the two-endpoint transform in original
coordinates, uniformly over the residue field, additive character and
positive radical dimension permitted at this fixed tangent width. -/
@[expose] def ordinaryScalarRows (n N : ℕ) : Prop :=
  ∃ b C p : ℕ,∀ (k : Type) [Field k] [Fintype k],p<ringChar k → N<ringChar k →
    ∀ (G : Poly k n),geoForm 3 G → effective G=N+2 →
    ∀ (m : ℕ),4≤m → m<N → N≤m+3 →
    ∀ (P : Pencil k N) (F : Poly k (N+2))
      (L : Vec k n →ₗ[k] Vec k (N+2)) (R : Vec k (N+2) →ₗ[k] Vec k n),
      m+finrank k P.commonRadical=N →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      (∀ y,L (R y)=y) → G=linearPullback L F →
      (∃ t : Vec k 2,t≠0 ∧ (P.matrix t).rank=m ∧ (P.matrix t).mulVecLin.ker=P.commonRadical) →
      (∀ t : Vec (Alg k) 2,t≠0 → 3≤(geometricMember P t).rank) →
    ∀ ψ : AddChar k ℂ,ψ≠1 →
      fitsFifth (fun z ↦ if front z∈vertex G then 0 else scalarPiece ψ G (L ⁻¹' P.regularRadicalMask)
        (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

/-- The geometric certificate and the full original opposite table
reduce the bounded-norm arithmetic certificate to its ordinary rows. -/
theorem residueCertificate_of_ordinaryRows (K : Type) [Field K] [NumberField K] (n N : ℕ)
    (seven : 7≤N) (rows : ordinaryScalarRows n N) : residueCertificate K n N := by
  obtain ⟨a,C,p,table⟩ := rows
  obtain ⟨v,opposite⟩ := originalOppositeRows n N seven
  obtain ⟨d,certificate⟩ := positiveGeometricCertificate N K n
  let b := max (n+(2+(N+2)+1)) (max a v)
  refine ⟨b,C,max p N,d,?_⟩
  intro F T big _ width g geo model
  obtain ⟨m,z,four,active,small,nz,sz,good⟩ := certificate F T big width geo model
  refine ⟨z,nz,sz,?_⟩
  intro k _ _ ρ char valid
  have cp := (le_max_left p N).trans_lt char
  have cn := (le_max_right p N).trans_lt char
  let G := map ρ F
  obtain ⟨gg,eff,shape⟩ := good k ρ valid
  obtain ⟨P,F₀,L,R,dim,form,split,eq,reg,ranks,H,O,adm,mask,low⟩ :=
    originalGeometry (by omega) four active cn gg eff shape
  obtain ⟨complex,V,mark,len,hyp,openSet,stable⟩ := adm
  have ab : admissibleOpen H O b := ⟨complex.enlarge (le_max_left ..),V,mark,len.trans (le_max_left ..),hyp,openSet,stable⟩
  refine ⟨m,four,active,small,P,F₀,L,R,dim,form,split,eq,H,O,ab,mask,low,?_⟩
  intro ψ nt
  have ordinary := table k cp cn G gg eff m four active small P F₀ L R dim form split eq reg ranks ψ nt
  rw [mask]
  exact ⟨ordinary.enlarge ((le_max_left ..).trans (le_max_right ..)),
    (opposite k G ψ cn gg eff nt m four active shape).enlarge ((le_max_right ..).trans (le_max_right ..))⟩

/-- For every fixed number field the original projective bounds follow
from the ordinary finite-field rows at the applicable tangent widths. -/
theorem largeRegularModuloRadical_of_ordinaryRows (ordinary : Claim.largeRegularPencil)
    (seven : Claim.cubicSevenfolds)
    (rows : ∀ n N : ℕ,10≤n → 7≤N → N+2≤n → ordinaryScalarRows n N) : Claim.largeRegularModuloRadical :=
  largeRegularModuloRadical_of_residueCertificates ordinary seven (fun K _ _ n N ten width fit ↦
    residueCertificate_of_ordinaryRows K n N width (rows n N ten width fit))

end DimensionGrowth.RegularRadical
