/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseConjugateDirections
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseConjugateDirections
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSectionLines
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Five projective points with no three collinear impose five independent
conditions on quadrics. Products of two linear forms give separators of
degree exactly two. This detects a projective line in every infinite
common base of six independent quaternary quadrics. -/

public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem baseSep_pair {f : ℕ} (M : NormalForms k 4 f)
    (none : ¬∃ U : Submodule k (Vec k 4), finrank k U=2 ∧ linearPoints U⊆M.base)
    (p q r : M.base) (pq : p≠q) (pr : p≠r) (qr : q≠r) :
    ∃ L : Poly k 4,L.IsHomogeneous 1 ∧ eval p.val.rep L≠0 ∧ eval q.val.rep L=0 ∧ eval r.val.rep L=0 := by
  have notSpan (x y : M.base) (distinct : x≠y) : x.val.rep∉k ∙ y.val.rep := by
    rintro h
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp h
    apply distinct
    apply Subtype.ext
    rw [←x.val.mk_rep,←y.val.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' k ..).mpr ⟨a,eq⟩
  let U := k ∙ q.val.rep ⊔ k ∙ r.val.rep
  have outside : p.val.rep∉U := by
    rintro on
    obtain ⟨x,hx,y,hy,rep⟩ := Submodule.mem_sup.mp on
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have na : a≠0 := fun z ↦ notSpan p r pr (Submodule.mem_span_singleton.mpr ⟨b,by simpa [z] using rep⟩)
    have nb : b≠0 := fun z ↦ notSpan p q pq (Submodule.mem_span_singleton.mpr ⟨a,by simpa [z] using rep⟩)
    have rq : r.val.rep∉k ∙ q.val.rep := notSpan r q qr.symm
    have sum := binaryRootSpan M (p:=a • q.val.rep) (q:=b • r.val.rep)
      (by rw [M.quadraticValue_scale,q.property,smul_zero]) (by rw [M.quadraticValue_scale,r.property,smul_zero])
      (rep.symm ▸ p.property)
    have same (x : Vec k 4) (c : k) (nc : c≠0) : k ∙ (c • x)=k ∙ x := by
      apply le_antisymm ((Submodule.span_singleton_le_iff_mem ..).mpr ((k ∙ x).smul_mem c (Submodule.mem_span_singleton_self _)))
      apply (Submodule.span_singleton_le_iff_mem ..).mpr
      exact Submodule.mem_span_singleton.mpr ⟨c⁻¹,inv_smul_smul₀ nc x⟩
    rw [same _ _ na,same _ _ nb] at sum
    exact none ⟨U,binarySpanRank q.val.rep_ne_zero rq,fun z hz ↦ sum hz⟩
  obtain ⟨l,nonzero,ker⟩ := U.exists_dual_map_eq_bot_of_notMem outside inferInstance
  have van (x : Vec k 4) (hx : x∈U) : l x=0 := (Submodule.map_le_iff_le_comap.mp ker.le) hx
  exact ⟨functionalPolynomial l,functionalPolynomial_hom l,(eval_functionalPolynomial l _).trans_ne nonzero,
    (eval_functionalPolynomial l _).trans (van _ ((show k ∙ q.val.rep≤U from le_sup_left) (Submodule.mem_span_singleton_self _))),
    (eval_functionalPolynomial l _).trans (van _ ((show k ∙ r.val.rep≤U from le_sup_right) (Submodule.mem_span_singleton_self _)))⟩

/-- At least six independent quadrics have an infinite projective base only if
they vanish on a whole projective line. The line is defined over the
same field when the hypothesis concerns that field's rational points. -/
theorem manyQuaternary_infiniteBase_line {f : ℕ} (M : NormalForms k 4 f) (six : 6 ≤ f)
    (infinite : M.base.Infinite) :
    ∃ U : Submodule k (Vec k 4), finrank k U=2 ∧ linearPoints U⊆M.base := by
  by_contra none
  let _ : Infinite M.base := Set.infinite_coe_iff.mpr infinite
  let z (i : Fin 5) : M.base := Infinite.natEmbedding M.base i.val
  have inj : Function.Injective z := (Infinite.natEmbedding M.base).injective.comp Fin.val_injective
  let W := homogeneousSubmodule (Fin 4) k 2
  let P := LinearMap.pi (fun i : Fin 5 ↦ (aeval (R:=k) (z i).val.rep).toLinearMap.comp W.subtype)
  have mark (i : Fin 5) : ∃ g : W, P g=Pi.single i 1 := by
    let v := i.succAbove
    have block (a b : Fin 4) (ab : a≠b) := baseSep_pair M none (z i) (z (v a)) (z (v b))
      (inj.ne (i.succAbove_ne a).symm) (inj.ne (i.succAbove_ne b).symm) (inj.ne (Fin.succAbove_right_injective.ne ab))
    obtain ⟨L,hL,atL,L₀,L₁⟩ := block 0 1 (by decide)
    obtain ⟨R,hR,atR,R₂,R₃⟩ := block 2 3 (by decide)
    let A := L*R
    let s := eval (z i).val.rep A
    have ns : s≠0 := by simpa only [s,A,map_mul] using mul_ne_zero atL atR
    refine ⟨⟨C s⁻¹*A,(hL.mul hR).C_mul _⟩,funext fun j ↦ ?_⟩
    change eval (z j).val.rep (C s⁻¹*A)=(Pi.single i (1:k) : Vec k 5) j
    rw [map_mul,eval_C]
    by_cases eq : j=i
    · subst j
      simpa only [Pi.single_eq_same] using inv_mul_cancel₀ ns
    rw [Pi.single_eq_of_ne eq]
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq eq
    change s⁻¹*eval (z (v a)).val.rep (L*R)=0
    rw [map_mul]
    have vanish : eval (z (v a)).val.rep L=0 ∨ eval (z (v a)).val.rep R=0 := by
      fin_cases a
      · exact Or.inl L₀
      · exact Or.inl L₁
      · exact Or.inr R₂
      · exact Or.inr R₃
    rw [mul_eq_zero.mpr vanish,mul_zero]
  have onto : Function.Surjective P := by
    choose g hg using mark
    intro y
    refine ⟨∑ i,y i • g i,?_⟩
    rw [map_sum]
    funext i
    simp [map_smul,hg,Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  have total := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,
    show finrank k W=10 by rw [show W=_ from rfl,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Fintype.card_fin,Nat.multichoose_eq];decide] at total
  let Q (j : Fin f) : W := ⟨M.outputs j,M.quadratic j⟩
  let q (j : Fin f) : P.ker := ⟨Q j,funext (fun i ↦ congrFun (z i).property j)⟩
  have independent : LinearIndependent k q := LinearIndependent.of_comp (W.subtype.comp P.ker.subtype) M.independent
  have upper := independent.fintype_card_le_finrank
  rw [Fintype.card_fin] at upper
  omega

/-- The six-output specialization used for the base-line normal form. -/
theorem sixQuaternary_infiniteBase_line (M : NormalForms k 4 6) (infinite : M.base.Infinite) :
    ∃ U : Submodule k (Vec k 4), finrank k U=2 ∧ linearPoints U⊆M.base :=
  manyQuaternary_infiniteBase_line M le_rfl infinite

end DimensionGrowth
