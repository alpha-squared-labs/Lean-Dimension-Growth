/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollRulings
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines

/-! The horizontal binary pencil controls all ruling parameters through a
point. Its double points have at most one value over each nonzero horizontal
vector, also when the pencil has a base direction. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineCubicScroll.Frame
variable {k : Type} [Field k] [IsAlgClosed k] {M : NormalForms k 4 4} (D : Frame M)

omit [IsAlgClosed k] in
private theorem point_eq_of_mem {p q : Point k 2} (h : p.rep∈q.submodule) : p=q :=
  Projectivization.submodule_injective (Submodule.eq_of_le_of_finrank_eq
    (p.submodule_eq ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h))
    (p.finrank_submodule.trans q.finrank_submodule.symm))

private theorem horizontal_roots (a : Vec k 2) :
    ∃ S : Finset (Point k 2),S.card≤2 ∧ ∀ (w : Vec k 4) (p : Point k 2),
      D.horizontal w=a → w∈(D.rulingMap p.rep).range →
      p∈S ∨ (a=0 ∧ (D.output w).2∈p.submodule) := by
  classical
  have proper : k ∙ a≠⊤ := by
    by_cases zero : a=0
    · rw [zero,Submodule.span_zero_singleton];exact bot_ne_top
    intro eq
    have cap := finrank_span_singleton (K:=k) zero
    rw [eq,finrank_top,finrank_fin_fun] at cap
    omega
  obtain ⟨f,nf,ann⟩ := (k ∙ a).exists_le_ker_of_lt_top proper.lt_top
  have fa : f a=0 := ann (Submodule.mem_span_singleton_self _)
  let Q := squareForm (f.comp D.q)
  have nq : Q≠0 := by
    intro h;apply nf;apply LinearMap.ext;intro y
    obtain ⟨t,rfl⟩ := D.ontoQ y
    exact LinearMap.congr_fun ((squareForm_eq_zero_iff _).mp h) t
  obtain ⟨S,cap,roots⟩ := SixRegular.binary_rootLines (by decide) (squareForm_hom _) nq
  refine ⟨S,cap,?_⟩
  rintro w p hw ⟨u,rfl⟩
  have coord : u=![u 0,u 1] := by funext i;fin_cases i <;> rfl
  have read := D.rulingMap_val p.rep (u 0) (u 1)
  rw [←coord] at read
  have first : u 0 • D.q (binaryMomentValue p.rep)=a := (congrArg Prod.fst read).symm.trans hw
  by_cases z : u 0=0
  · refine Or.inr ⟨by simpa [z] using first.symm,?_⟩
    simp only [read,z,zero_smul,zero_add,p.submodule_eq]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have eq := congrArg f first
  rw [map_smul,fa,smul_eq_mul] at eq
  have van := (squareForm_eval (f.comp D.q) p.rep).trans ((mul_eq_zero.mp eq).resolve_left z)
  obtain ⟨r,hr,mem⟩ := (roots p.rep).mp van
  exact Or.inl ((point_eq_of_mem mem).symm ▸ hr)

/-- There are at most two ruling directions over every nonzero horizontal
output and at most three through any nonzero point of the directrix. -/
theorem pointRulings (w : Vec k 4) (nw : w≠0) :
    ∃ S : Finset (Point k 2),S.card≤(if D.horizontal w=0 then 3 else 2) ∧
      ∀ p : Point k 2,w∈(D.rulingMap p.rep).range → p∈S := by
  classical
  obtain ⟨S,cap,roots⟩ := D.horizontal_roots (D.horizontal w)
  by_cases first : D.horizontal w=0
  · have nz : (D.output w).2≠0 := fun z ↦ nw (D.output.map_eq_zero_iff.mp (Prod.ext first z))
    let p := Projectivization.mk k (D.output w).2 nz
    refine ⟨insert p S,by simp only [first,ite_true];exact (Finset.card_insert_le ..).trans (by omega),fun r hr ↦ ?_⟩
    rcases roots w r rfl hr with inside|⟨_,mem⟩
    · exact Finset.mem_insert_of_mem inside
    · have le : p.submodule≤r.submodule := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr mem)
      have e : p=r := Projectivization.submodule_injective (Submodule.eq_of_le_of_finrank_eq le
        (p.finrank_submodule.trans r.finrank_submodule.symm))
      exact e ▸ Finset.mem_insert_self ..
  · exact ⟨S,by simpa only [first,ite_false] using cap,fun p h ↦ (roots w p rfl h).resolve_right (fun h ↦ first h.1)⟩

end DimensionGrowth.SingleLineCubicScroll.Frame
