/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollGraph
import Mathlib.Algebra.Module.Submodule.Union
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines

/-! In the cubic surface image of the single-line count with surface image all projective lines are
members of the binary ruling, with at most two exceptional lines. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll.Frame
variable {k : Type} [Field k] {M : NormalForms k 4 4} (D : Frame M)

def horizontal : Vec k 4 →ₗ[k] Vec k 2 :=
  (LinearMap.fst k (Vec k 2) (Vec k 2)).comp D.output.toLinearMap

def graphSpace (T : Vec k 2 →ₗ[k] Vec k 2) : Submodule k (Vec k 4) :=
  (D.output.symm.toLinearMap.comp ((LinearMap.id (R:=k) (M:=Vec k 2)).prod T)).range

private theorem ruling_scale (x : Vec k 2) (s a b : k) :
    D.rulingMap (s • x) ![a,b]=D.rulingMap x ![a*s^2,b*s] := by
  apply D.output.injective
  rw [D.rulingMap_val,D.rulingMap_val,moment_smul,map_smul,map_smul,smul_smul,smul_smul,smul_smul]

theorem rulingMap_injective (x : Vec k 2) (nx : x≠0) : Function.Injective (D.rulingMap x) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u zero
  have coord : ![u 0,u 1]=u := by funext i;fin_cases i <;> rfl
  have v := congrArg D.output zero
  rw [←coord,D.rulingMap_val,map_zero] at v
  have first : u 0 • D.q (binaryMomentValue x)=0 := congrArg Prod.fst v
  have second : u 0 • D.h (binaryMomentValue x)+u 1 • x=0 := congrArg Prod.snd v
  have a : u 0=0 := by
    by_contra nz
    apply D.outside x nx ((smul_eq_zero.mp first).resolve_left nz)
    have eq := congrArg ((u 0)⁻¹ • ·) (eq_neg_of_add_eq_zero_left second)
    rw [inv_smul_smul₀ nz,smul_neg,smul_smul] at eq
    exact Submodule.mem_span_singleton.mpr ⟨-((u 0)⁻¹*u 1),by rw [neg_smul,←eq]⟩
  have b : u 1=0 := (smul_eq_zero.mp (by simpa [a] using second)).resolve_right nx
  funext i;fin_cases i <;> assumption

theorem ruling_finrank (x : Vec k 2) (nx : x≠0) : finrank k (D.rulingMap x).range=2 :=
  (LinearMap.finrank_range_of_inj (D.rulingMap_injective x nx)).trans (finrank_fin_fun ..)

private theorem restrictedGraph [IsAlgClosed k] (W : Submodule k (Vec k 4)) (two : finrank k W=2)
    (line : (W : Set _)⊆zeroLocus k (vanishingIdeal k (Set.range M.mapValue)))
    (sur : Function.Surjective (D.horizontal.comp W.subtype)) :
    ∃ T,W=D.graphSpace T ∧ ∀ y,D.output.symm (y,T y)∈zeroLocus k (vanishingIdeal k (Set.range M.mapValue)) := by
  let R := D.horizontal.comp W.subtype
  let E := LinearEquiv.ofBijective R ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [two,finrank_fin_fun])).mpr sur,sur⟩
  let T := (LinearMap.snd k (Vec k 2) (Vec k 2)).comp ((D.output.toLinearMap.comp W.subtype).comp E.symm.toLinearMap)
  have val (y) : D.output.symm (y,T y)=(E.symm y).val := by
    apply D.output.injective
    rw [D.output.apply_symm_apply]
    exact Prod.ext (E.apply_symm_apply y).symm rfl
  refine ⟨T,?_,fun y ↦ val y ▸ line (E.symm y).property⟩
  ext w
  constructor
  · intro hw
    refine ⟨E ⟨w,hw⟩,?_⟩
    exact (val _).trans (congrArg Subtype.val (E.symm_apply_apply ⟨w,hw⟩))
  rintro ⟨y,rfl⟩
  exact val y ▸ (E.symm y).property

private theorem verticalCases [IsAlgClosed k] (W : Submodule k (Vec k 4)) (two : finrank k W=2)
    (line : (W : Set _)⊆zeroLocus k (vanishingIdeal k (Set.range M.mapValue)))
    (small : ¬Function.Surjective (D.horizontal.comp W.subtype)) :
    W=D.horizontal.ker ∨ ∃ p : Point k 2,W=(D.rulingMap p.rep).range := by
  classical
  let R := D.horizontal.comp W.subtype
  obtain ⟨f,nf,ann⟩ := R.range.exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr (fun eq ↦ small (LinearMap.range_eq_top.mp eq)))
  let Q := squareForm (f.comp D.q)
  have nz : Q≠0 := by
    intro zero
    have fp := (squareForm_eq_zero_iff (f.comp D.q)).mp zero
    apply nf
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := D.ontoQ y
    exact LinearMap.congr_fun fp x
  obtain ⟨S,_,roots⟩ := SixRegular.binary_rootLines (by decide) (squareForm_hom _) nz
  let A : Option S → Submodule k (Vec k 4)
    | none => D.horizontal.ker
    | some p => (D.rulingMap p.val.rep).range
  have cover (w : W) : ∃ i,w.val∈A i := by
    by_cases eq : D.horizontal w.val=0
    · exact ⟨none,eq⟩
    obtain ⟨x,a,b,_,rep⟩ := D.closure_ruling _ (line w.property)
    have pair := congrArg D.output rep
    rw [D.rulingMap_val] at pair
    have hv : D.horizontal w.val=a • D.q (binaryMomentValue x) := congrArg Prod.fst pair
    have na : a≠0 := fun z ↦ eq (by rw [hv,z,zero_smul])
    have zero : f (D.horizontal w.val)=0 := ann ⟨w,rfl⟩
    rw [hv,map_smul,smul_eq_mul] at zero
    have van : eval x Q=0 := (squareForm_eval _ _).trans ((mul_eq_zero.mp zero).resolve_left na)
    obtain ⟨p,mem,pin⟩ := (roots x).mp van
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (p.submodule_eq ▸ pin)
    exact ⟨some ⟨p,mem⟩,![a*s^2,b*s],(rep.trans (by rw [←hs,D.ruling_scale])).symm⟩
  have contained : ∃ i,W≤A i := by
    by_contra! none
    obtain ⟨w,off⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun i ↦ (A i).comap W.subtype)
      (fun i z ↦ none i (Submodule.comap_subtype_eq_top.mp z))
    obtain ⟨i,hi⟩ := cover w
    exact off i hi
  obtain ⟨i,incl⟩ := contained
  cases i with
  | none =>
    have sur : Function.Surjective D.horizontal := fun x ↦ ⟨D.output.symm (x,0),congrArg Prod.fst (D.output.apply_symm_apply _)⟩
    have dim := D.horizontal.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
    exact Or.inl (Submodule.eq_of_le_of_finrank_eq incl (by change finrank k W=finrank k D.horizontal.ker;omega))
  | some p =>
    exact Or.inr ⟨p.val,Submodule.eq_of_le_of_finrank_eq incl (two.trans (D.ruling_finrank _ p.val.rep_ne_zero).symm)⟩

/-- A uniform exceptional list for all projective lines on the original
cubic image, with at most the directrix and one transverse graph line. -/
theorem imageLines [IsAlgClosed k] :
    ∃ E : Finset (Submodule k (Vec k 4)),E.card≤2 ∧ ∀ W : Submodule k (Vec k 4),finrank k W=2 →
      (W : Set _)⊆zeroLocus k (vanishingIdeal k (Set.range M.mapValue)) →
      W∈E ∨ ∃ p : Point k 2,W=(D.rulingMap p.rep).range := by
  classical
  let graph (T : Vec k 2 →ₗ[k] Vec k 2) := ∀ y,D.output.symm (y,T y)∈zeroLocus k (vanishingIdeal k (Set.range M.mapValue))
  by_cases has : ∃ T,graph T
  · obtain ⟨T,ht⟩ := has
    refine ⟨{D.horizontal.ker,D.graphSpace T},Finset.card_insert_le .. |>.trans (by simp),fun W two line ↦ ?_⟩
    by_cases sur : Function.Surjective (D.horizontal.comp W.subtype)
    · obtain ⟨U,rfl,hu⟩ := D.restrictedGraph W two line sur
      rw [D.graphLine_unique hu ht];simp
    rcases D.verticalCases W two line sur with rfl|ordinary
    · simp
    · exact Or.inr ordinary
  refine ⟨{D.horizontal.ker},by simp,fun W two line ↦ ?_⟩
  by_cases sur : Function.Surjective (D.horizontal.comp W.subtype)
  · obtain ⟨T,_,ht⟩ := D.restrictedGraph W two line sur
    exact (has ⟨T,ht⟩).elim
  rcases D.verticalCases W two line sur with rfl|ordinary
  · simp
  · exact Or.inr ordinary

end DimensionGrowth.SingleLineCubicScroll.Frame
