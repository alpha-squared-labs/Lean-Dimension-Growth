/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollScalarCut
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollRulings
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines

/-! Away from the directrix, an output pencil on the ruling of the
displacement has at most two-dimensional incidence outside the ordinary
endpoint chart. Arbitrary original masks have the same top-component gain. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineCubicScroll.Frame
variable {k : Type} [Field k] [IsAlgClosed k] {M : NormalForms k 4 4} (D : Frame M)

omit [IsAlgClosed k] in
private theorem actualRuling (t : Vec k 4) (l : Point k 2) (pin : D.baseCoordinate t∈l.submodule) :
    M.mapValue t∈(D.rulingMap l.rep).range := by
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (l.submodule_eq ▸ pin)
  refine ⟨![s^2,D.source t 3*s],D.output.injective ?_⟩
  rw [D.rulingMap_val,D.values,←D.baseCoordinate_val,←hs,moment_smul,map_smul,map_smul,smul_smul]

omit [IsAlgClosed k] in
private theorem horizontal_ruling {x : Vec k 2} {w : Vec k 4} (hw : w∈(D.rulingMap x).range) :
    D.horizontal w∈k ∙ D.q (binaryMomentValue x) := by
  obtain ⟨u,rfl⟩ := hw
  have eq := D.rulingMap_val x (u 0) (u 1)
  rw [show ![u 0,u 1]=u by funext i;fin_cases i <;> rfl] at eq
  exact Submodule.mem_span_singleton.mpr ⟨u 0,(congrArg Prod.fst eq).symm⟩

omit [IsAlgClosed k] in
private theorem direction_of_equal {x : Vec k 2} (nx : D.q (binaryMomentValue x)≠0)
    (l : Point k 2) (eq : (D.rulingMap x).range=(D.rulingMap l.rep).range) : x∈l.submodule := by
  have first : D.q (binaryMomentValue l.rep)≠0 := by
    intro zero
    have h : D.rulingMap x ![1,0]∈(D.rulingMap l.rep).range := eq ▸ LinearMap.mem_range_self _ _
    have vanish := D.horizontal_ruling h
    rw [zero,Submodule.span_zero_singleton,Submodule.mem_bot] at vanish
    apply nx
    change (D.output (D.rulingMap x ![1,0])).1=0 at vanish
    simpa [D.rulingMap_val] using vanish
  have mem : D.rulingMap x ![0,1]∈(D.rulingMap l.rep).range := eq ▸ LinearMap.mem_range_self _ _
  obtain ⟨u,hu⟩ := mem
  have e := congrArg D.output hu
  rw [←show ![u 0,u 1]=u by funext i;fin_cases i <;> rfl,D.rulingMap_val,D.rulingMap_val] at e
  have q : u 0 • D.q (binaryMomentValue l.rep)=0 := by simpa using congrArg Prod.fst e
  have z := (smul_eq_zero.mp q).resolve_right first
  have out : u 1 • l.rep=x := by simpa [z] using congrArg Prod.snd e
  exact l.submodule_eq ▸ Submodule.mem_span_singleton.mpr ⟨u 1,out⟩

private theorem finiteDirectionCut (p v : Vec k 4) (ind : v∉k ∙ M.mapValue p) (R : Finset (Point k 2)) :
    dimAtMost {z∈twoEndpointFiber M p v | ∃ l∈R,
      (v∉(D.rulingMap l.rep).range ∨ M.mapValue p∉(D.rulingMap l.rep).range) ∧
      M.mapValue ((back z 0+back z 1) • front z+back z 1 • p)∈(D.rulingMap l.rep).range} 2 := by
  classical
  induction R using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert q R _ ih =>
    let W := (D.rulingMap q.rep).range
    by_cases h : v∉W ∨ M.mapValue p∉W
    · apply dimAtMost_subset _ (dimAtMost_union (D.otherPlane_dimension p v ind W h) ih)
      rintro z ⟨hz,l,mem,off,on⟩
      rcases Finset.mem_insert.mp mem with rfl|old
      · exact Or.inl ⟨hz,on⟩
      exact Or.inr ⟨hz,l,old,off,on⟩
    apply dimAtMost_subset _ ih
    rintro z ⟨hz,l,mem,off,on⟩
    rcases Finset.mem_insert.mp mem with rfl|old
    · exact (h off).elim
    exact ⟨hz,l,old,off,on⟩

/-- On the ruling of the displacement, endpoints whose binary coordinate
leaves that ruling occupy dimension at most two. -/
theorem naturalRuling_offChart (p v : Vec k 4) (nx : D.q (binaryMomentValue (D.baseCoordinate p))≠0)
    (ind : v∉k ∙ M.mapValue p)
    (pencil : Submodule.span k ({v,M.mapValue p} : Set (Vec k 4))=(D.rulingMap (D.baseCoordinate p)).range) :
    dimAtMost {z∈twoEndpointFiber M p v | D.baseCoordinate (front (n:=2) z)∉k ∙ D.baseCoordinate p} 2 := by
  classical
  let x := D.baseCoordinate p
  let a := D.q (binaryMomentValue x)
  let W := (D.rulingMap x).range
  have proper : k ∙ a≠⊤ := by
    have rank := finrank_span_singleton (K:=k) nx
    intro top
    rw [top,finrank_top,finrank_fin_fun] at rank
    omega
  obtain ⟨f,nf,ann⟩ := (k ∙ a).exists_le_ker_of_lt_top proper.lt_top
  let Q := squareForm (f.comp D.q)
  have nQ : Q≠0 := by
    intro zero
    have zeros := (squareForm_eq_zero_iff _).mp zero
    apply nf
    apply LinearMap.ext
    intro t
    obtain ⟨y,rfl⟩ := D.ontoQ t
    exact LinearMap.congr_fun zeros y
  obtain ⟨R,_,roots⟩ := SixRegular.binary_rootLines (by decide) (squareForm_hom _) nQ
  apply dimAtMost_subset _ (D.finiteDirectionCut p v ind R)
  rintro z ⟨hit,off⟩
  let t := front (n:=2) z
  let b := back z 0
  let r := back z 1
  let u := (b+r) • t+r • p
  have uv : M.mapValue u= -((b+r) • v+(b*r) • M.mapValue p) := twoEndpoint_clearedCentre M p v hit
  have vw : v∈W := by rw [show W=Submodule.span k ({v,M.mapValue p} : Set _) from pencil.symm];exact Submodule.subset_span (by simp)
  have pw : M.mapValue p∈W := by rw [show W=Submodule.span k ({v,M.mapValue p} : Set _) from pencil.symm];exact Submodule.subset_span (by simp)
  have uw : M.mapValue u∈W := by rw [uv];exact W.neg_mem (W.add_mem (W.smul_mem _ vw) (W.smul_mem _ pw))
  have val : D.horizontal (M.mapValue u)=D.q (binaryMomentValue (D.baseCoordinate u)) :=
    (congrArg Prod.fst (D.values u)).trans (by rw [D.baseCoordinate_val])
  have zero : eval (D.baseCoordinate u) Q=0 := (squareForm_eval _ _).trans (by change f (D.q _)=0;rw [←val];exact ann (D.horizontal_ruling uw))
  obtain ⟨l,mem,ul⟩ := (roots (D.baseCoordinate u)).mp zero
  refine ⟨hit,l,mem,?_,D.actualRuling u l ul⟩
  by_contra! both
  let V := (D.rulingMap l.rep).range
  have incl : W≤V := by
    rw [show W=Submodule.span k ({v,M.mapValue p} : Set _) from pencil.symm]
    exact Submodule.span_le.mpr (Set.pair_subset_iff.mpr both)
  have nonzero : x≠0 := by
    intro z
    apply nx
    change D.q (binaryMomentValue x)=0
    simp [z,show binaryMomentValue (0 : Vec k 2)=0 by funext i;fin_cases i <;> simp [binaryMomentValue]]
  have eq : W=V := Submodule.eq_of_le_of_finrank_eq incl ((D.ruling_finrank x nonzero).trans (D.ruling_finrank _ l.rep_ne_zero).symm)
  have xl := D.direction_of_equal nx l eq
  have sub : k ∙ x=l.submodule := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr xl)) ((finrank_span_singleton nonzero).trans l.finrank_submodule.symm)
  have sum : (b+r) • D.baseCoordinate t+r • x∈l.submodule := by
    rw [show (b+r) • D.baseCoordinate t+r • x=D.baseCoordinate u by simp [u,x]];exact ul
  have live : b+r≠0 := right_ne_zero_of_mul hit.1
  have scale : (b+r) • D.baseCoordinate t∈l.submodule := by
    simpa only [add_sub_cancel_right] using l.submodule.sub_mem sum (l.submodule.smul_mem r (show x∈l.submodule from xl))
  exact off (sub ▸ (l.submodule.smul_mem_iff live).mp scale)

/-- Every three-dimensional component of every retained original mask
on the displacement ruling has the four independent Fourier directions. -/
theorem naturalRuling_fourDirections (two : (2:k)≠0) (three : (3:k)≠0) (p v : Vec k 4)
    (nx : D.q (binaryMomentValue (D.baseCoordinate p))≠0) (ind : v∉k ∙ M.mapValue p)
    (pencil : Submodule.span k ({v,M.mapValue p} : Set (Vec k 4))=(D.rulingMap (D.baseCoordinate p)).range)
    (S C : Set (Vec k (4+2))) (inside : S⊆twoEndpointFiber M p v) (top : topComponent S C 3) :
    4≤finrank k (outputDirections (segreEndpointCoefficients M p) C) := by
  let Z := {z∈twoEndpointFiber M p v | D.baseCoordinate (front (n:=2) z)∉k ∙ D.baseCoordinate p}
  have np : D.baseCoordinate p≠0 := by
    intro z
    apply nx
    simp [z,show binaryMomentValue (0 : Vec k 2)=0 by funext i;fin_cases i <;> simp [binaryMomentValue]]
  exact D.ordinary_fourDirections two three p v np (pencil ▸ Submodule.subset_span (by simp)) ind (S \ Z) C
    (fun _ h ↦ inside h.1) (fun z hz ↦ by
      by_contra h;exact hz.2 ⟨inside hz.1,h⟩)
    (topComponent_diff_small top (D.naturalRuling_offChart p v nx ind pencil))

end DimensionGrowth.SingleLineCubicScroll.Frame
