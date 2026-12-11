/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSixSpaceDescent
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSixSpaceDescent
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightUniqueSixSpace
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilIsotropicComponent

/-! Recover the geometric tangent pencil in any frame of the descended
six-space. A change of normal lifts can translate the six tangent coordinates.
The second difference in a tangent direction removes this translation. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.MovingEightPair

variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)]

omit [NeZero (3:k)] in
private theorem dual_action {n : ℕ} (e : Vec k n ≃ₗ[k] Vec k n) :
    ∃ d : Vec k n ≃ₗ[k] Vec k n, ∀ (M A : Mat k n), M.IsSymm → A.IsSymm →
      (∀ x,quad M x=quad A (e x)) → ∀ x,d (M *ᵥ x)=A *ᵥ e x := by
  let b := dotProductEquiv k (Fin n)
  let d := (b.trans e.symm.dualMap).trans b.symm
  refine ⟨d,fun M A sm sa form x ↦ ?_⟩
  have paired (z y : Vec k n) : dot (d z) (e y)=dot z y := by
    change (b (b.symm _)) (e y) = _
    rw [b.apply_symm_apply]
    change dot z (e.symm (e y))=_
    rw [e.symm_apply_apply]
  apply b.injective
  apply LinearMap.ext
  intro v
  obtain ⟨y,rfl⟩ := e.surjective v
  change dot (d (M *ᵥ x)) (e y)=dot (A *ᵥ e x) (e y)
  rw [paired]
  change (M *ᵥ x) ⬝ᵥ y=(A *ᵥ e x) ⬝ᵥ e y
  rw [dotProduct_comm (M *ᵥ x) y,dotProduct_comm (A *ᵥ e x) (e y)]
  have mixed (B : Mat k n) (sym : B.IsSymm) (v w : Vec k n) :
      quad B (v+w)-quad B v-quad B w=2*(w ⬝ᵥ B *ᵥ v) := by
    change (v+w) ⬝ᵥ B *ᵥ (v+w)-v ⬝ᵥ B *ᵥ v-w ⬝ᵥ B *ᵥ w=_
    simp only [Matrix.mulVec_add,add_dotProduct,dotProduct_add]
    rw [sym.dotProduct_mulVec_comm (x:=v) (y:=w)]
    ring
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  rw [←mixed M sm,←mixed A sa,←e.map_add,form,form,form]

/-- The first normal polars on the six-space are the geometric moving
pencil up to changes of normal, tangent, and dual tangent coordinates. -/
theorem geometric_tangent_comparison [Infinite k] {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (moving : movingEight F) (L : Vec k 6 →ₗ[k] Vec k 8) (N : Vec k 2 →ₗ[k] Vec k 8)
    (E : (Vec k 6 × Vec k 2) ≃ₗ[k] Vec k 8) (split : ∀ x t,E (x,t)=L x+N t)
    (van : ∀ x,eval (L x) F=0) (M : Vec k 2 → Mat k 6) (sym : ∀ t,(M t).IsSymm)
    (tangent : ∀ t x,quad (M t) x=eval (L x) (polar F (N t))) :
    ∃ (Q : Pencil k 2) (r : Vec k 2 ≃ₗ[k] Vec k 2) (e d : Vec k 6 ≃ₗ[k] Vec k 6),
      Q.regular ∧ (∀ t,t≠0 → Q.matrix t≠0) ∧
      ∀ t x,d (M t *ᵥ x)=tangentMatrix (r t) (Q.matrix (r t)) *ᵥ e x := by
  obtain ⟨U,⟨hq,hc,base,sur,reg,all⟩,defF⟩ := (MovingEightSpecialization.moving_iff F).mp moving
  let Q := U.pencil hq hc
  let D := sixPencil Q U.b (U.forms 2) (fun _ ↦ hq _) (hq 2)
  have inj : Function.Injective U.A.mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr sur
  let C := (LinearEquiv.ofBijective U.A.mulVecLin ⟨inj,sur⟩).trans (tangentFrame k)
  have value (w) : eval w F=quad (D.matrix (C w).2) (C w).1+
      dot (fun i ↦ eval (C w).2 (D.b i)) (C w).1+eval (C w).2 D.C := by
    rw [←defF,U.original_eval]
    exact six_value _ Q U.b (U.forms 2) _ _ (model_axis U hq hc) _
  have inject : Function.Injective L := by
    intro x y eq
    have h (z) : E (z,0)=L z := by rw [split,map_zero,add_zero]
    exact congrArg Prod.fst (E.injective ((h x).trans (eq.trans (h y).symm)))
  let T := U.A.mulVecLin.comp L
  have sub : T.range=(normalProjection k).ker := by
    apply sixSpace_unique U.equation Q U.b (U.forms 2) reg (minRank_of_nonzero Q all)
      (fun i ↦ hq _) (hq 2) base (model_axis U hq hc)
    · have it : Function.Injective T := inj.comp inject
      rw [LinearMap.finrank_range_of_inj it,finrank_fin_fun]
    · rintro _ ⟨v,rfl⟩
      exact (U.original_eval (L v)).symm.trans (defF ▸ van v)
  have zero (x) : (C (L x)).2=0 := by
    have h : normalProjection k (T x)=0 := show T x∈(normalProjection k).ker from sub ▸ T.mem_range_self x
    funext i; fin_cases i <;> first | exact congrFun h 0 | exact congrFun h 1
  let J := (LinearMap.fst k (Vec k 6) (Vec k 2)).comp (C.toLinearMap.comp L)
  let R := (LinearMap.snd k (Vec k 6) (Vec k 2)).comp (C.toLinearMap.comp N)
  have ji : Function.Injective J := by
    intro x y eq
    exact inject (C.injective (Prod.ext eq ((zero x).trans (zero y).symm)))
  have rs : Function.Surjective R := by
    intro t
    obtain ⟨v,hv⟩ := C.surjective (0,t)
    obtain ⟨⟨x,s⟩,rfl⟩ := E.surjective v
    rw [split,map_add] at hv
    refine ⟨s,?_⟩
    change (C (N s)).2=t
    simpa only [Prod.snd_add,zero,zero_add] using congrArg Prod.snd hv
  let e := LinearEquiv.ofBijective J ⟨ji,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp ji⟩
  let r := LinearEquiv.ofBijective R ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr rs,rs⟩
  obtain ⟨d,dual⟩ := dual_action e
  refine ⟨Q,r,e,d,reg,all,fun t ↦ dual _ _ (sym t) (tangential_sym _ ((Q.sym₀.smul _).add (Q.sym₁.smul _))) ?_⟩
  intro x
  rw [tangent,D.model_tangentPolar hom C.toLinearMap value (zero x)]
  change quad (D.matrix (r t)) (e x)=_
  rw [show D.matrix (r t)=_ from six_matrix ..]

end DimensionGrowth.MovingEightPair
