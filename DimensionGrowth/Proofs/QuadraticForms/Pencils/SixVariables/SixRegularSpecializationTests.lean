/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSpecializationFrame
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.Algebra.MvPolynomial.Funext

/-! Finite coefficient tests simultaneously preserve a geometric regular
direction and minimum rank three in every nonzero binary direction. -/

public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.SixRegular
variable {R : Type} [CommRing R] {n m : ℕ}

private theorem pencilTests (U : Frame R n m) : ∃ T : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
    (φ : R →+* k) (ψ : R →+* l), (∀ a∈T,φ a=0 ↔ ψ a=0) →
    (∃ t,((U.change φ).matrixAt t).det≠0) → (∀ t,t≠0 → 3≤((U.change φ).matrixAt t).rank) →
    (∃ t,((U.change ψ).matrixAt t).det≠0) ∧ (∀ t,t≠0 → 3≤((U.change ψ).matrixAt t).rank) := by
  let M : Mat (Poly R 2) m := fun i j ↦ X 0*C (U.member 0 i j)+X 1*C (U.member 1 i j)
  let E := Fintype.equivFin ((Fin 3 ↪ Fin m) × (Fin 3 ↪ Fin m))
  let Q i := (M.submatrix (E.symm i).1 (E.symm i).2).det
  let D := M.det
  obtain ⟨T,zero⟩ := jointZeros_onlyOrigin_tests Q
  let S := D.support.image D.coeff
  refine ⟨T∪S,?_⟩
  intro k l _ _ _ _ φ ψ same reg minRank
  have specialize {K : Type} [Field K] (ρ : R →+* K) (t : Vec K 2) : M.map (eval₂Hom ρ t)=(U.change ρ).matrixAt t := by
    ext i j
    change eval₂Hom ρ t (X 0*C (U.member 0 i j)+X 1*C (U.member 1 i j))=_
    simp [Frame.matrixAt,Frame.change,Frame.member]
  have detEq {K : Type} [Field K] (ρ : R →+* K) (t : Vec K 2) : eval t (map ρ D)=((U.change ρ).matrixAt t).det := by
    change eval t (map ρ M.det)=_; rw [RingHom.map_det,RingHom.map_det]
    exact congrArg Matrix.det (by simpa [RingHom.mapMatrix_apply,Matrix.map_map,Function.comp_def,eval_map] using specialize ρ t)
  have dNZ : map φ D≠0 := by
    obtain ⟨t,d⟩ := reg
    intro gone; exact d (by rw [←detEq,gone,map_zero])
  have nD : map ψ D≠0 := fun gone ↦ dNZ (coefficientTests _ _ _ (fun a ha ↦ (same a (Finset.mem_union_right _ ha)).symm) gone)
  have minor {K : Type} [Field K] (ρ : R →+* K) (t : Vec K 2) (i) :
      eval₂ ρ t (Q i)=(((U.change ρ).matrixAt t).submatrix (E.symm i).1 (E.symm i).2).det := by
    rw [show eval₂ ρ t (Q i)=(eval₂Hom ρ t) ((M.submatrix (E.symm i).1 (E.symm i).2).det) from rfl,RingHom.map_det,←specialize]
    rfl
  have faithful {K : Type} [Field K] (ρ : R →+* K) (t : Vec K 2) :
      (∀ i,eval₂ ρ t (Q i)=0) ↔ ¬3≤((U.change ρ).matrixAt t).rank := by
    rw [flagFrame_rank_iff_minor]
    constructor
    · rintro z ⟨a,b,c⟩
      apply c
      simpa only [minor,E.symm_apply_apply] using z (E (a,b))
    · intro none i
      rw [minor]
      by_contra ne
      exact none ⟨_,_,ne⟩
  refine ⟨?_,?_⟩
  · by_contra! every
    apply nD; apply MvPolynomial.funext; intro t; rw [detEq,every,map_zero]
  · have old (t : Vec k 2) (z : ∀ i,eval₂ φ t (Q i)=0) : t=0 := by
      by_contra nt; exact (faithful φ t).mp z (minRank t nt)
    have new := (zero k l φ ψ (fun a ha ↦ same _ (Finset.mem_union_left _ ha))).mp old
    intro t nt
    by_contra fail
    exact nt (new t ((faithful ψ t).mpr fail))

private abbrev Parameters (m n : ℕ) := (Fin (m+2) × Fin n) ⊕ (Fin 2 × Fin m × Fin m) ⊕ (Fin m × AffineTerms 2 2) ⊕ AffineTerms 2 3

private def universal (R : Type) [CommRing R] (m n : ℕ) : Frame (Poly R (Fintype.card (Parameters m n))) n m :=
  let e := Fintype.equivFin (Parameters m n)
  ⟨fun i j ↦ X (e (.inl (i,j))),fun i j h ↦ X (e (.inr (.inl (i,j,h)))),
    fun i ↦ homogeneousComponent 2 (affineFromCoefficients (fun t : AffineTerms 2 2 ↦ X (e (.inr (.inr (.inl (i,t))))))),
    homogeneousComponent 3 (affineFromCoefficients (fun t : AffineTerms 2 3 ↦ X (e (.inr (.inr (.inr t))))))⟩

private theorem universal_recovers {k : Type} [Field k] (φ : R →+* k) (U : Frame k n m)
    (hq : ∀ i,(U.forms i).IsHomogeneous 2) (hc : U.tail.IsHomogeneous 3) :
    ∃ x : Vec k (Fintype.card (Parameters m n)),(universal R m n).change (eval₂Hom φ x)=U := by
  let e := Fintype.equivFin (Parameters m n)
  let data : Parameters m n → k := Sum.elim (fun z ↦ U.A z.1 z.2) (Sum.elim (fun z ↦ U.entries z.1 z.2.1 z.2.2)
    (Sum.elim (fun z ↦ (U.forms z.1).coeff z.2.val) (fun t ↦ U.tail.coeff t.val)))
  let x := data ∘ e.symm
  let α := eval₂Hom φ x
  have q (i : Fin m) : MvPolynomial.map α ((universal R m n).forms i)=U.forms i := by
    simp only [universal,boundary_map_homogeneousComponent,map_affineFromCoefficients]
    have co : (α ∘ (fun t : AffineTerms 2 2 ↦ (X (e (.inr (.inr (.inl (i,t))))) : Poly R _)))=fun t ↦ (U.forms i).coeff t.val :=
      funext fun t ↦ by simp [α,x,data,e]
    rw [co,affineFromCoefficients_recover _ (hq i).totalDegree_le,homogeneousComponent_eq_self (hq i)]
  have c : MvPolynomial.map α (universal R m n).tail=U.tail := by
    simp only [universal,boundary_map_homogeneousComponent,map_affineFromCoefficients]
    have co : (α ∘ (fun t : AffineTerms 2 3 ↦ (X (e (.inr (.inr (.inr t)))) : Poly R _)))=fun t ↦ U.tail.coeff t.val :=
      funext fun t ↦ by simp [α,x,data,e]
    rw [co,affineFromCoefficients_recover _ hc.totalDegree_le,homogeneousComponent_eq_self hc]
  have a : (universal R m n).A.map α=U.A := by
    ext i j
    change α (X (e (.inl (i,j))))=U.A i j
    simp [α,x,data,e]
  have b : (fun i ↦ ((universal R m n).entries i).map α)=U.entries := by
    funext i j h
    change α (X (e (.inr (.inl (i,j,h)))))=U.entries i j h
    simp [α,x,data,e]
  exact ⟨x,by rw [Frame.change,a,b,funext q,c]⟩

/-- Tests in the original coefficient ring specialize the whole pencil model. -/
theorem reductionTestsAt (m : ℕ) (F : Poly R n) : ∃ T : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
    (φ : R →+* k) (ψ : R →+* l), (∀ a∈T,φ a=0 ↔ ψ a=0) → geoModelAt m (map φ F) → geoModelAt m (map ψ F) := by
  let V := universal R m n
  let d := V.original-map C F
  obtain ⟨T,pencil⟩ := pencilTests V
  obtain ⟨U,ranks⟩ := determinantFrame_rankTests V.A (m+2)
  let S := (T∪U)∪d.support.image d.coeff
  obtain ⟨W,transfer⟩ := polynomialFrame_specialization S
  refine ⟨W,?_⟩
  intro k l _ _ _ _ φ ψ same old
  obtain ⟨B,⟨hq,hc,sur,reg,low⟩,form⟩ := (model_iff_at m _).mp old
  obtain ⟨x,oldEq⟩ := universal_recovers φ B hq hc
  obtain ⟨y,keep⟩ := transfer k l φ ψ same x
  let α := eval₂Hom φ x
  let β := eval₂Hom ψ y
  have equal (a) (ha : a∈S) : α a=0 ↔ β a=0 := keep a ha
  change V.change α=B at oldEq
  have pol {K : Type} [Field K] (ρ : R →+* K) (t) : map (eval₂Hom ρ t) d=(V.change (eval₂Hom ρ t)).original-map ρ F := by
    rw [show d=_ from rfl,map_sub,Frame.original_map,MvPolynomial.map_map,show (eval₂Hom ρ t).comp C=ρ from RingHom.ext fun _ ↦ eval₂_C ..]
  have oldD : map α d=0 := by rw [show map α d= _ from pol φ x]; change (V.change α).original-map φ F=0; rw [oldEq,form,sub_self]
  have newD := coefficientTests d α β (fun a ha ↦ equal a (Finset.mem_union_right _ (by simpa only [Finset.mem_image] using ha))) oldD
  have both := pencil k l α β (fun a ha ↦ equal a (Finset.mem_union_left _ (Finset.mem_union_left _ ha))) (oldEq ▸ reg) (oldEq ▸ low)
  have matrix : V.A.map α=B.A := congrArg Frame.A oldEq
  have rank : (V.A.map α).rank=(m+2) := by simpa [matrix] using Matrix.mulVec_surjective_iff_rank_eq_card.mp sur
  have rk := (ranks k l α β (fun a ha ↦ equal a (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))).mp rank
  apply (model_iff_at m _).mpr
  exact ⟨V.change β,⟨fun _ ↦ (homogeneousComponent_isHomogeneous ..).map β,(homogeneousComponent_isHomogeneous ..).map β,
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa [Frame.change] using rk),both⟩,sub_eq_zero.mp ((pol ψ y).symm.trans newD)⟩

theorem reductionTests (F : Poly R n) : ∃ T : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
    (φ : R →+* k) (ψ : R →+* l), (∀ a∈T,φ a=0 ↔ ψ a=0) → geoModel (map φ F) → geoModel (map ψ F) :=
  reductionTestsAt 6 F

end DimensionGrowth.SixRegular
