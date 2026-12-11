/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalPencilRankTests
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargeRegularRadicalHeights
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSpecializationTests
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization
import Mathlib.Algebra.MvPolynomial.Funext

/-! Specialize the full positive-radical binary pencil in the original
cubic coordinates. The same frame realizes its common kernel dimension,
its maximum rank, and the rank lower bound at every geometric direction. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.RegularRadical
open SixRegular
variable {R k : Type} [CommRing R] [Field k] {n N : ℕ}

/-- A geometric model retaining the dimension of the nonsingular quotient. -/
@[expose] def geometricModel (N m : ℕ) (F : Poly k n) : Prop :=
  ∃ P : Pencil k N,P.hasModel F ∧ P.minRank 3 ∧ (stacked P.M₀ P.M₁).rank=m ∧
    ∃ t : Vec k 2,t≠0 ∧ (P.matrix t).rank=m

private theorem model_frame [Infinite k] (F : Poly k n) (P : Pencil k N) (model : P.hasModel F) :
    ∃ U : Frame k n N, U.member 0=P.M₀ ∧ U.member 1=P.M₁ ∧
      (∀ i,(U.forms i).IsHomogeneous 2) ∧ U.tail.IsHomogeneous 3 ∧ Function.Surjective U.A.mulVec ∧ U.original=F := by
  obtain ⟨D,onto,val⟩ := model
  let e := splitEndpointCoordinates k N 2
  let L := e.symm.toLinearMap.comp D
  let U : Frame k n N := ⟨L.toMatrix',![P.M₀,P.M₁],P.b,P.C⟩
  have read (M : Mat k N) (sm : M.IsSymm) (i j) : M (min i j) (max i j)=M i j := by
    rcases le_total i j with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h]; exact sm.apply _ _
  have m₀ : U.member 0=P.M₀ := funext fun i ↦ funext fun j ↦ read _ P.sym₀ i j
  have m₁ : U.member 1=P.M₁ := funext fun i ↦ funext fun j ↦ read _ P.sym₁ i j
  have mat (t) : U.matrixAt t=P.matrix t := by rw [Frame.matrixAt,Pencil.matrix,m₀,m₁]
  have image (x) : U.A *ᵥ x=L x := L.toMatrix'_mulVec x
  refine ⟨U,m₀,m₁,P.bquad,P.cubic,fun u ↦ ?_,?_⟩
  · obtain ⟨v,hv⟩ := (e.symm.surjective.comp onto) u
    exact ⟨v,(image v).trans hv⟩
  · apply MvPolynomial.funext
    intro x
    have pt : e (L x)=D x := e.apply_symm_apply _
    rw [U.original_eval,U.equation_eval,image]
    change quad (U.matrixAt (e (L x)).2) (e (L x)).1+dot (fun i ↦ eval (e (L x)).2 (P.b i)) (e (L x)).1+eval (e (L x)).2 P.C=_
    rw [pt,mat,val]

/-- Every good specialization of the original equation admits a frame
in which the same two ranks and the nonzero-direction floor hold. -/
theorem geometricModel_tests (N m : ℕ) (F : Poly R n) : ∃ T : Finset R,
    ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a∈T,φ a=0 ↔ ψ a=0) →
      geometricModel N m (map φ F) → geometricModel N m (map ψ F) := by
  let V := SixRegular.universal R N n
  let d := V.original-map C F
  obtain ⟨T,pencil⟩ := frameRankTests V m
  obtain ⟨U,ranks⟩ := determinantFrame_rankTests V.A (N+2)
  let S := (T∪U)∪d.support.image d.coeff
  obtain ⟨W,transfer⟩ := polynomialFrame_specialization S
  refine ⟨W,?_⟩
  intro k l _ _ _ _ φ ψ same old
  obtain ⟨P,model,floor,stack,peak⟩ := old
  obtain ⟨B,b₀,b₁,hq,hc,sur,form⟩ := model_frame _ P model
  obtain ⟨x,oldEq⟩ := SixRegular.universal_recovers φ B hq hc
  obtain ⟨y,keep⟩ := transfer k l φ ψ same x
  let α := eval₂Hom φ x
  let β := eval₂Hom ψ y
  let D := V.change β
  have equal (a) (ha : a∈S) : α a=0 ↔ β a=0 := keep a ha
  change V.change α=B at oldEq
  have pol {K : Type} [Field K] (ρ : R →+* K) (t) : map (eval₂Hom ρ t) d=(V.change (eval₂Hom ρ t)).original-map ρ F := by
    rw [show d=_ from rfl,map_sub,Frame.original_map,MvPolynomial.map_map,show (eval₂Hom ρ t).comp C=ρ from RingHom.ext fun _ ↦ eval₂_C ..]
  have oldD : map α d=0 := by rw [show map α d= _ from pol φ x]; change (V.change α).original-map φ F=0; rw [oldEq,form,sub_self]
  have newD := coefficientTests d α β (fun a ha ↦ equal a (Finset.mem_union_right _ (by simpa only [Finset.mem_image] using ha))) oldD
  have original : D.original=map ψ F := sub_eq_zero.mp ((pol ψ y).symm.trans newD)
  have matrix : V.A.map α=B.A := congrArg Frame.A oldEq
  have rank : (V.A.map α).rank=N+2 := by simpa [matrix] using Matrix.mulVec_surjective_iff_rank_eq_card.mp sur
  have rk := (ranks k l α β (fun a ha ↦ equal a (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))).mp rank
  have onto : Function.Surjective D.A.mulVec := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa [D,Frame.change] using rk)
  obtain ⟨st,spectrum⟩ := pencil k l α β (fun a ha ↦ equal a (Finset.mem_union_left _ (Finset.mem_union_left _ ha)))
  rw [oldEq,b₀,b₁] at st
  have members (t) : (V.change α).matrixAt t=P.matrix t := by rw [oldEq,Frame.matrixAt,b₀,b₁,Pencil.matrix]
  let Q := D.pencil (fun i ↦ (homogeneousComponent_isHomogeneous ..).map β) ((homogeneousComponent_isHomogeneous ..).map β)
  let e := splitEndpointCoordinates l N 2
  refine ⟨Q,⟨e.toLinearMap.comp D.A.mulVecLin,e.surjective.comp onto,fun z ↦ ?_⟩,?_,st.mp stack,?_⟩
  · rw [←original]; exact (D.original_eval z).trans (D.equation_eval _)
  · intro t nt
    obtain ⟨s,ns,eq⟩ := (spectrum (D.matrixAt t).rank).mpr ⟨t,nt,rfl⟩
    exact (floor s ns).trans_eq ((congrArg Matrix.rank (members s).symm).trans eq)
  · obtain ⟨t,nt,rk⟩ := peak
    exact (spectrum m).mp ⟨t,nt,(congrArg Matrix.rank (members t)).trans rk⟩

end DimensionGrowth.RegularRadical
