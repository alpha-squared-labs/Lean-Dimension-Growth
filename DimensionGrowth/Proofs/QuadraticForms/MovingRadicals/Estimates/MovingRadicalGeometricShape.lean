/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalGeometricSpecialization
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalGeometricSpecialization
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSpecializationTests
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization

/-! Specialization of the minimum, maximum and common-kernel dimension
of the same moving pencil on the original cubic. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingRadical
open SixRegular RegularRadical
variable {R k : Type} [CommRing R] [Field k] {n N : ℕ}

/-- The generic rank and the common kernel are recorded separately. -/
@[expose] def geometricShape (N r f : ℕ) (F : Poly k n) : Prop :=
  ∃ P : Pencil k N,P.hasModel F ∧ P.minRank 3 ∧ (stacked P.M₀ P.M₁).rank=N-f ∧
    (∃ t : Vec k 2,t≠0 ∧ (P.matrix t).rank=r) ∧ ∀ t,(P.matrix t).rank≤r

/-- Every good specialization of the original equation admits a frame
in which the same two ranks and the nonzero-direction floor hold. -/
theorem geometricShape_tests (N r f : ℕ) (F : Poly R n) : ∃ T : Finset R,
    ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a∈T,φ a=0 ↔ ψ a=0) →
      geometricShape N r f (map φ F) → geometricShape N r f (map ψ F) := by
  let V := SixRegular.universal R N n
  let d := V.original-map C F
  obtain ⟨T,pencil⟩ := frameRankTests V (N-f)
  obtain ⟨U,ranks⟩ := determinantFrame_rankTests V.A (N+2)
  let S := (T∪U)∪d.support.image d.coeff
  obtain ⟨W,transfer⟩ := polynomialFrame_specialization S
  refine ⟨W,?_⟩
  intro k l _ _ _ _ φ ψ same old
  obtain ⟨P,model,floor,stack,peak,upper⟩ := old
  obtain ⟨B,b₀,b₁,hq,hc,sur,form⟩ := RegularRadical.model_frame _ P model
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
  refine ⟨Q,⟨e.toLinearMap.comp D.A.mulVecLin,e.surjective.comp onto,fun z ↦ ?_⟩,?_,st.mp stack,?_,?_⟩
  · rw [←original]; exact (D.original_eval z).trans (D.equation_eval _)
  · intro t nt
    obtain ⟨s,ns,eq⟩ := (spectrum (D.matrixAt t).rank).mpr ⟨t,nt,rfl⟩
    exact (floor s ns).trans_eq ((congrArg Matrix.rank (members s).symm).trans eq)
  · obtain ⟨t,nt,rk⟩ := peak
    exact (spectrum r).mp ⟨t,nt,(congrArg Matrix.rank (members t)).trans rk⟩

  · intro t
    by_cases zero : t=0
    · simp [zero,Pencil.matrix]
    obtain ⟨v,nv,rv⟩ := (spectrum (D.matrixAt t).rank).mpr ⟨t,zero,rfl⟩
    exact ((congrArg Matrix.rank (members v)).symm.trans rv) ▸ upper v

end DimensionGrowth.MovingRadical
