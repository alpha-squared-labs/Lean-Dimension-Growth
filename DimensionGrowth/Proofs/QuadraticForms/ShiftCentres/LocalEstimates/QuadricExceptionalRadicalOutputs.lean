/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricExceptionalEndpointSpans
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputOriginalHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Recover the whole radical output system from its common linear
factor on a fully effective cubic with three radical directions. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- In the exceptional flag the common factor contains the tangent span
and all multiples of it by normal linear forms are actual radical polars. -/
theorem quadricRadical_commonFactor_fullOutputs {k : Type} [Field k] [Infinite k] [NeZero (2:k)]
    {n r : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (full : effective F = n)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H r)
    (width : finrank k S + 3 = n) (radical : finrank k A = 3)
    (w : Vec k n) (nw : w ≠ 0)
    (factor : ∀ a ∈ A, ∀ x : Vec k n, w ⬝ᵥ x = 0 → eval x (polar F a) = 0) :
    let l := dotProductEquiv k (Fin n) w
    S ≤ l.ker ∧ ∀ z : Dual k (Vec k n), S ≤ z.ker →
      ∃ a ∈ A, ∀ x, eval x (polar F a) = l x * z x := by
  let l := dotProductEquiv k (Fin n) w
  let d := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have dimKer : effective F + finrank k d.ker = n := (vertex_kernel_rank F).2
  have inj : Function.Injective d :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  let D := d.comp A.subtype
  have di : Function.Injective D := inj.comp A.subtype_injective
  have transl (a : A) (x s : Vec k n) (hs : s ∈ S) :
      eval (x+s) (polar F a.val) = eval x (polar F a.val) := by
    let M := hessian F a.val
    have van : M *ᵥ s = 0 := normalFlag_radicalHessian hom flag a.property s hs
    have diag (t : Vec k n) : t ⬝ᵥ M *ᵥ t = 2 * eval t (polar F a.val) := by
      change t ⬝ᵥ hessian F a.val *ᵥ t = _
      rw [←cubicHessianMap_apply hom]
      exact (quadricHessian_spec (cubicPolar_homogeneous hom a.val)).2.2 t
    apply mul_left_cancel₀ (NeZero.ne (2:k))
    rw [←diag,←diag,mulVec_add,van,add_zero,add_dotProduct,
      (hessian_isSymm F a.val).dotProduct_mulVec_comm (x:=s) (y:=x),van,dotProduct_zero,add_zero]
  have normal : S ≤ l.ker := by
    intro v hv
    by_contra off
    have nv : l v ≠ 0 := off
    have zero (a : A) : D a = 0 := by
      apply MvPolynomial.funext
      intro x
      let u := -(l x / l v) • v
      have hu : u ∈ S := S.smul_mem _ hv
      have test : l (x+u) = 0 := by simp [u,div_mul_cancel₀ _ nv]
      change eval x (polar F a.val) = eval x 0
      rw [←transl a x u hu,factor _ a.property _ test,map_zero]
    have bot : D.range = ⊥ := LinearMap.range_eq_bot.mpr (LinearMap.ext zero)
    have dims := LinearMap.finrank_range_of_inj di
    rw [bot,finrank_bot,radical] at dims
    omega
  have linear : (linForm w).IsHomogeneous 1 := (homogeneousSubmodule (Fin n) k 1).sum_mem
    fun i _ ↦ (isHomogeneous_X k i).C_mul _
  have evalW (x) : eval x (linForm w) = l x := by simp [linForm,l,dotProduct]
  obtain ⟨p,np⟩ := DFunLike.ne_iff.mp ((dotProductEquiv k _).map_ne_zero_iff.mpr nw)
  change l p ≠ 0 at np
  let E : S.dualAnnihilator →ₗ[k] Poly k n := {
    toFun := fun z ↦ linForm w * functionalPolynomial z.val
    map_add' := fun z u ↦ MvPolynomial.funext fun x ↦ by
      simp [eval_functionalPolynomial,mul_add]
    map_smul' := fun c z ↦ MvPolynomial.funext fun x ↦ by
      simp [eval_functionalPolynomial,smul_eq_C_mul]; ring }
  have contained : D.range ≤ E.range := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨B,eq⟩ := linForm_dvd_of_vanish w nw (polar F a.val) (factor _ a.property)
    have top := congrArg (homogeneousComponent 2) (eq.trans (mul_comm ..))
    rw [homogeneousComponent_eq_self (cubicPolar_homogeneous hom a.val),component_mul_form linear] at top
    obtain ⟨b,eb⟩ := homogeneous_one (homogeneousComponent_mem 1 B)
    let z := dotProductEquiv k (Fin n) b
    have value (x) : eval x (polar F a.val) = l x * z x := by
      rw [top,ite_eq_left (by decide),eb,map_mul,evalW]
      simp [linForm,z,dotProduct,mul_comm]
    have az : z ∈ S.dualAnnihilator := (S.mem_dualAnnihilator _).mpr (by
      intro s hs
      have t := transl a p s hs
      rw [value,value,map_add,map_add,show l s=0 from normal hs,add_zero] at t
      exact add_eq_left.mp (mul_left_cancel₀ np t))
    refine ⟨⟨z,az⟩,MvPolynomial.funext fun x ↦ ?_⟩
    change eval x (linForm w * functionalPolynomial z) = eval x (polar F a.val)
    rw [map_mul,evalW,eval_functionalPolynomial,value]
  have rank := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  rw [finrank_fin_fun] at rank
  have bound := LinearMap.finrank_range_le E
  have dimD := LinearMap.finrank_range_of_inj di
  have upper : finrank k E.range ≤ finrank k D.range := calc
    _ ≤ finrank k S.dualAnnihilator := bound
    _ = finrank k A := by omega
    _ = _ := dimD.symm
  have both : D.range = E.range := Submodule.eq_of_le_of_finrank_le contained upper
  refine ⟨normal,?_⟩
  intro z hz
  let Z : S.dualAnnihilator := ⟨z,(S.mem_dualAnnihilator z).mpr (fun _ hs ↦ hz hs)⟩
  obtain ⟨a,eq⟩ : E Z ∈ D.range := both ▸ LinearMap.mem_range_self E Z
  refine ⟨a.val,a.property,fun x ↦ ?_⟩
  change eval x (D a) = _
  rw [eq]
  change eval x (linForm w * functionalPolynomial z) = _
  rw [map_mul,evalW,eval_functionalPolynomial]

/-- Over the algebraic closure when two is invertible, a marked exceptional
factor itself suffices for the two-span conclusion on the effective space.
The square and mixed witnesses are produced from the cubic. -/
theorem quadricExceptionalEndpoint_spans_of_flag_of_odd {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]
    {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (full : effective F = n)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H 4)
    (width : finrank k S + 3 = n) (radical : finrank k A = 3)
    (J : Submodule k (Vec k n)) (jdim : finrank k J + 1 = n) (off : J ≠ H)
    (factor : ∀ a ∈ A, ∀ x ∈ J, eval x (polar F a) = 0) :
    ∃ Z₁ Z₂ : Set (Vec k n), ∀ (A' S' : Submodule k (Vec k n)) (r : ℕ),
      normalFlag F A' S' H r → finrank k S' + 3 = n → (S' : Set _) = Z₁ ∨ (S' : Set _) = Z₂ := by
  have hdim := flag.2.2.1
  have proper : J ≠ ⊤ := by rintro rfl; rw [finrank_top,finrank_fin_fun] at jdim; omega
  obtain ⟨l,nl,lker⟩ := J.exists_le_ker_of_lt_top proper.lt_top
  have dk := Module.Dual.finrank_ker_add_one_of_ne_zero nl
  rw [finrank_fin_fun] at dk
  have ker : J = l.ker := Submodule.eq_of_le_of_finrank_eq lker (by omega)
  let w := (dotProductEquiv k (Fin n)).symm l
  have nw : w ≠ 0 := (dotProductEquiv k _).symm.map_ne_zero_iff.mpr nl
  have coord : dotProductEquiv k (Fin n) w = l := (dotProductEquiv k _).apply_symm_apply l
  have val (x : Vec k n) : w ⬝ᵥ x = l x := DFunLike.congr_fun coord x
  have many := quadricRadical_commonFactor_fullOutputs hom full flag width radical w nw
    (fun a ha x hx ↦ factor a ha x (ker ▸ (show l x = 0 from (val x).symm.trans hx)))
  dsimp only at many
  rw [coord] at many
  have nle : ¬ H ≤ J := fun incl ↦ off (Submodule.eq_of_le_of_finrank_eq incl (by omega)).symm
  obtain ⟨v,vh,vj⟩ := Set.not_subset.mp nle
  have lv : l v ≠ 0 := show v ∉ l.ker from ker ▸ vj
  have nonzero : l.comp H.subtype ≠ 0 := fun eq ↦ lv (DFunLike.congr_fun eq (⟨v,vh⟩ : H))
  have td := Module.Dual.finrank_ker_add_one_of_ne_zero nonzero
  rw [LinearMap.ker_comp,←Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at td
  have into : S ≤ H ⊓ l.ker := le_inf flag.2.1 many.1
  have dim : finrank k S + 1 = finrank k (H ⊓ l.ker : Submodule k (Vec k n)) := by omega
  obtain ⟨t,z,tT,zt,core⟩ := relativeHyperplane_equation into dim
  have sz : S ≤ z.ker := core ▸ inf_le_right
  obtain ⟨a,ha,mix⟩ := many.2 z sz
  obtain ⟨b,hb,sq⟩ := many.2 l many.1
  obtain ⟨Z₁,Z₂,bound⟩ := quadricExceptionalEndpoint_spans_of_odd hom H l z a b ((l v)⁻¹ • v) t
    (into (flag.1 ha)) (flag.2.1 (flag.1 hb)) (H.smul_mem _ vh)
    (by simp [lv]) tT zt (fun x _ ↦ (sq x).trans (pow_two _).symm)
    (fun x _ ↦ (mix x).trans (mul_comm ..)) dim.symm
  exact ⟨Z₁,Z₂,fun A' S' r other dw ↦ bound A' S' r other (by omega)⟩

theorem quadricExceptionalEndpoint_spans_of_flag {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (full : effective F = n)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H 4)
    (width : finrank k S + 3 = n) (radical : finrank k A = 3)
    (J : Submodule k (Vec k n)) (jdim : finrank k J + 1 = n) (off : J ≠ H)
    (factor : ∀ a ∈ A, ∀ x ∈ J, eval x (polar F a) = 0) :
    ∃ Z₁ Z₂ : Set (Vec k n), ∀ (A' S' : Submodule k (Vec k n)) (r : ℕ),
      normalFlag F A' S' H r → finrank k S' + 3 = n → (S' : Set _) = Z₁ ∨ (S' : Set _) = Z₂ :=
  quadricExceptionalEndpoint_spans_of_flag_of_odd hom full flag width radical J jdim off factor

end DimensionGrowth
