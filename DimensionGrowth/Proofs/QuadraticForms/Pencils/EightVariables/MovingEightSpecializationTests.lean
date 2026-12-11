/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSpecializationFrame
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! Finite coefficient tests for the complete moving pencil over algebraic
closures. Frame coefficients and the regular direction specialize jointly;
the absence of a zero pencil member is also preserved on every direction. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.MovingEightSpecialization
variable {R : Type} [CommRing R] {n : ℕ}

private theorem pencil_tests (U : Frame R n) : ∃ T : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
    (φ : R →+* k) (ψ : R →+* l), (∀ a∈T,φ a=0 ↔ ψ a=0) →
    (∃ t,((U.change φ).matrixAt t).det≠0) → (∀ t,t≠0 → (U.change φ).matrixAt t≠0) →
    (∃ t,((U.change ψ).matrixAt t).det≠0) ∧ (∀ t,t≠0 → (U.change ψ).matrixAt t≠0) := by
  let M : Mat (Poly R 2) 2 := fun i j ↦ X 0*C (U.member 0 i j)+X 1*C (U.member 1 i j)
  let E := Fintype.equivFin (Fin 2 × Fin 2)
  let Q i := M (E.symm i).1 (E.symm i).2
  let D := M.det
  obtain ⟨T,zero⟩ := jointZeros_onlyOrigin_tests Q
  let S := D.support.image D.coeff
  refine ⟨T∪S,?_⟩
  intro k l _ _ _ _ φ ψ same reg no
  have specialize {K : Type} [Field K] (ρ : R →+* K) (t : Vec K 2) : M.map (eval₂Hom ρ t)=(U.change ρ).matrixAt t := by
    ext i j
    change eval₂Hom ρ t (X 0*C (U.member 0 i j)+X 1*C (U.member 1 i j))=_
    simp [Frame.matrixAt,Frame.member_map]
  have detEq {K : Type} [Field K] (ρ : R →+* K) (t : Vec K 2) : eval t (map ρ D)=((U.change ρ).matrixAt t).det := by
    change eval t (map ρ M.det)=_; rw [RingHom.map_det,RingHom.map_det]
    exact congrArg Matrix.det (by simpa [RingHom.mapMatrix_apply,Matrix.map_map,Function.comp_def,eval_map] using specialize ρ t)
  have dNZ : map φ D≠0 := by
    obtain ⟨t,d⟩ := reg
    intro gone; exact d (by rw [←detEq,gone,map_zero])
  have nD : map ψ D≠0 := fun gone ↦ dNZ (coefficientTests _ _ _ (fun a ha ↦ (same a (Finset.mem_union_right _ ha)).symm) gone)
  have faithful {K : Type} [Field K] (ρ : R →+* K) (t : Vec K 2) : (∀ i,eval₂ ρ t (Q i)=0) ↔ (U.change ρ).matrixAt t=0 := by
    rw [←specialize]; constructor
    · intro z; ext i j; simpa [Q] using z (E (i,j))
    · intro mat i; exact congrFun (congrFun mat (E.symm i).1) (E.symm i).2
  refine ⟨?_,?_⟩
  · by_contra! every
    apply nD; apply MvPolynomial.funext; intro t; rw [detEq,every,map_zero]
  · have old (t : Vec k 2) (z : ∀ i,eval₂ φ t (Q i)=0) : t=0 := by by_contra nt; exact no t nt ((faithful φ t).mp z)
    have new := (zero k l φ ψ (fun a ha ↦ same _ (Finset.mem_union_left _ ha))).mp old
    exact fun t nt mat ↦ nt (new t ((faithful ψ t).mpr mat))

private abbrev Parameters (n : ℕ) := (Fin 8 × Fin n) ⊕ (Fin 2 × Fin 3) ⊕ (Fin 5 × AffineTerms 2 2) ⊕ AffineTerms 2 3

private def universal (R : Type) [CommRing R] (n : ℕ) : Frame (Poly R (Fintype.card (Parameters n))) n :=
  let e := Fintype.equivFin (Parameters n)
  ⟨fun i j ↦ X (e (.inl (i,j))),fun i j ↦ X (e (.inr (.inl (i,j)))),
    fun i ↦ homogeneousComponent 2 (affineFromCoefficients (fun t : AffineTerms 2 2 ↦ X (e (.inr (.inr (.inl (i,t))))))),
    homogeneousComponent 3 (affineFromCoefficients (fun t : AffineTerms 2 3 ↦ X (e (.inr (.inr (.inr t))))))⟩

private theorem universal_recovers {k : Type} [Field k] (φ : R →+* k) (U : Frame k n)
    (hq : ∀ i,(U.forms i).IsHomogeneous 2) (hc : U.tail.IsHomogeneous 3) :
    ∃ x : Vec k (Fintype.card (Parameters n)),(universal R n).change (eval₂Hom φ x)=U := by
  let e := Fintype.equivFin (Parameters n)
  let data : Parameters n → k := Sum.elim (fun z ↦ U.A z.1 z.2) (Sum.elim (fun z ↦ U.entries z.1 z.2)
    (Sum.elim (fun z ↦ (U.forms z.1).coeff z.2.val) (fun t ↦ U.tail.coeff t.val)))
  let x := data ∘ e.symm
  let α := eval₂Hom φ x
  have q (i : Fin 5) : MvPolynomial.map α ((universal R n).forms i)=U.forms i := by
    simp only [universal,boundary_map_homogeneousComponent,map_affineFromCoefficients]
    have co : (α ∘ (fun t : AffineTerms 2 2 ↦ (X (e (.inr (.inr (.inl (i,t))))) : Poly R _)))=fun t ↦ (U.forms i).coeff t.val :=
      funext fun t ↦ by simp [α,x,data,e]
    rw [co,affineFromCoefficients_recover _ (hq i).totalDegree_le,homogeneousComponent_eq_self (hq i)]
  have c : MvPolynomial.map α (universal R n).tail=U.tail := by
    simp only [universal,boundary_map_homogeneousComponent,map_affineFromCoefficients]
    have co : (α ∘ (fun t : AffineTerms 2 3 ↦ (X (e (.inr (.inr (.inr t)))) : Poly R _)))=fun t ↦ U.tail.coeff t.val :=
      funext fun t ↦ by simp [α,x,data,e]
    rw [co,affineFromCoefficients_recover _ hc.totalDegree_le,homogeneousComponent_eq_self hc]
  have a : (universal R n).A.map α=U.A := by
    ext i j
    change α (X (e (.inl (i,j))))=U.A i j
    simp [α,x,data,e]
  have b : (fun i j ↦ α ((universal R n).entries i j))=U.entries := by funext i j; simp [universal,α,x,data,e]
  exact ⟨x,by rw [Frame.change,a,b,funext q,c]⟩

/-- The test scalars belong to the original coefficient ring, independently
of both geometric frames and the fields realizing them. -/
theorem reductionTests (F : Poly R n) : ∃ T : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
    (φ : R →+* k) (ψ : R →+* l), (∀ a∈T,φ a=0 ↔ ψ a=0) → movingEight (map φ F) → movingEight (map ψ F) := by
  let V := universal R n
  let d := V.original-map C F
  let H := V.forms 2
  obtain ⟨T,pencil⟩ := pencil_tests V
  obtain ⟨U,ranks⟩ := determinantFrame_rankTests V.A 8
  let S := (T∪U)∪(d.support.image d.coeff ∪ H.support.image H.coeff)
  obtain ⟨W,transfer⟩ := polynomialFrame_specialization S
  refine ⟨W,?_⟩
  intro k l _ _ _ _ φ ψ same old
  obtain ⟨B,⟨hq,hc,nh,sur,reg,no⟩,form⟩ := (moving_iff _).mp old
  obtain ⟨x,oldEq⟩ := universal_recovers φ B hq hc
  obtain ⟨y,keep⟩ := transfer k l φ ψ same x
  let α := eval₂Hom φ x
  let β := eval₂Hom ψ y
  have equal (a) (ha : a∈S) : α a=0 ↔ β a=0 := keep a ha
  change V.change α=B at oldEq
  have pol {K : Type} [Field K] (ρ : R →+* K) (t) : map (eval₂Hom ρ t) d=(V.change (eval₂Hom ρ t)).original-map ρ F := by
    rw [show d=_ from rfl,map_sub,Frame.original_map,MvPolynomial.map_map,show (eval₂Hom ρ t).comp C=ρ from RingHom.ext fun _ ↦ eval₂_C ..]
  have oldD : map α d=0 := by rw [show map α d= _ from pol φ x]; change (V.change α).original-map φ F=0; rw [oldEq,form,sub_self]
  have newD := coefficientTests d α β (fun a ha ↦ equal a (Finset.mem_union_right _ (Finset.mem_union_left _ (by simpa only [Finset.mem_image] using ha)))) oldD
  have base : map α H≠0 := by change (V.change α).forms 2≠0; rwa [oldEq]
  have newH : map β H≠0 := fun gone ↦ base (coefficientTests H β α (fun a ha ↦ (equal a (Finset.mem_union_right _ (Finset.mem_union_right _ (by simpa only [Finset.mem_image] using ha)))).symm) gone)
  have both := pencil k l α β (fun a ha ↦ equal a (Finset.mem_union_left _ (Finset.mem_union_left _ ha))) (oldEq ▸ reg) (oldEq ▸ no)
  have matrix : V.A.map α=B.A := congrArg Frame.A oldEq
  have rank : (V.A.map α).rank=8 := by simpa [matrix] using Matrix.mulVec_surjective_iff_rank_eq_card.mp sur
  have rk := (ranks k l α β (fun a ha ↦ equal a (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))).mp rank
  apply (moving_iff _).mpr
  exact ⟨V.change β,⟨fun _ ↦ (homogeneousComponent_isHomogeneous ..).map β,(homogeneousComponent_isHomogeneous ..).map β,
    newH,Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa [Frame.change] using rk),both⟩,sub_eq_zero.mp ((pol ψ y).symm.trans newD)⟩

end DimensionGrowth.MovingEightSpecialization
