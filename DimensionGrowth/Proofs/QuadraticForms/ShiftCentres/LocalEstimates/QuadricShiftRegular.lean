/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftFibres
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The regular normal parameters at transverse rank three. Three
independent symmetric radical polars cannot have a common one-dimensional
image on every parameter of H through a regular low-rank displacement. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private theorem imageLine_le {U : Submodule k (Vec k n)} (rank : finrank k U ≤ 1)
    {x : Vec k n} (hx : x ∈ U) (nz : x ≠ 0) : U ≤ k ∙ x := by
  have eq : k ∙ x = U := Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) (by rwa [finrank_span_singleton nz])
  exact eq.ge

private theorem spanPoint_hyperplane (H : Submodule k (Vec k n)) (dim : finrank k H+1=n)
    {p : Vec k n} (out : p ∉ H) : H ⊔ k ∙ p = ⊤ := by
  have lt : H < H ⊔ k ∙ p := lt_of_le_of_ne le_sup_left (fun eq ↦ out
    (show p ∈ H by rw [eq]; exact (le_sup_right : k ∙ p ≤ H ⊔ k ∙ p) (Submodule.mem_span_singleton_self p)))
  have size := Submodule.finrank_lt_finrank_of_lt lt
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top,finrank_fin_fun]
  omega

private theorem symmetric_zero_on_hyperplane {M : Mat k n} (sym : M.IsSymm)
    {H : Submodule k (Vec k n)} (dim : finrank k H+1=n) {v : Vec k n} (out : v ∉ H)
    (zero : ∀ x ∈ H, M *ᵥ x = 0) (atV : v ⬝ᵥ M *ᵥ v=0) : M=0 := by
  have top := spanPoint_hyperplane H dim out
  let f := dotProductEquiv k (Fin n) (M *ᵥ v)
  have test : (⊤ : Submodule k (Vec k n)) ≤ f.ker := by
    rw [← top]
    refine sup_le (fun x hx ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · change (M *ᵥ v) ⬝ᵥ x = 0
      rw [dotProduct_comm,sym.dotProduct_mulVec_comm,zero x hx,dotProduct_zero]
    · exact (dotProduct_comm _ _).trans atV
  have mv : M *ᵥ v=0 := by
    funext i
    have eq : (M *ᵥ v) ⬝ᵥ Pi.single i 1 = 0 := test (Submodule.mem_top (x:=Pi.single i 1))
    simpa using eq
  have all : (⊤ : Submodule k (Vec k n)) ≤ M.mulVecLin.ker := by
    rw [← top]
    exact sup_le zero (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr mv))
  ext i j
  have eq : M *ᵥ Pi.single j 1=0 := all (Submodule.mem_top (x:=Pi.single j 1))
  simpa using congrFun eq i

/-- Three active Hessians leave a nonzero member after any two scalar
linear tests on their directions. -/
private theorem active_after_twoTests [Infinite k] [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (A : Submodule k (Vec k n)) (active : n+3 ≤ effective F+finrank k A)
    (u v : Vec k n →ₗ[k] k) : ∃ a ∈ A, u a=0 ∧ v a=0 ∧ hessian F a≠0 := by
  let t := (u.prod v).comp A.subtype
  let D := cubicHessianMap F
  have size : effective F+finrank k D.ker = n := by
    rw [show D=cubicHessianMap F from rfl,cubicHessianMap_ker hom]
    exact (vertex_kernel_rank F).2
  by_contra! vanish
  have sub : t.ker.map A.subtype ≤ D.ker := by
    rintro _ ⟨a,ha,rfl⟩
    have eq : (u a.val,v a.val) = (0,0) := ha
    change cubicHessianMap F a.val=0
    exact (cubicHessianMap_apply hom _).trans (vanish a a.property (congrArg Prod.fst eq) (congrArg Prod.snd eq))
  have ker := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at ker
  have rk := t.finrank_range_add_finrank_ker
  have small := Submodule.finrank_le t.range
  have two : finrank k t.range ≤ 2 := by simpa using small
  omega

private theorem pointHyperplane_exists (H : Submodule k (Vec k n)) (dim : finrank k H+1=n) :
    ∃ v : Vec k n, v ∉ H := by
  by_contra! all
  have top : H = ⊤ := eq_top_iff.mpr fun x _ ↦ all x
  rw [top,finrank_top,finrank_fin_fun] at dim
  omega

private theorem line_scalar_test {u g x : Vec k n} (unit : u ⬝ᵥ g ≠ 0)
    (mem : x ∈ k ∙ g) (zero : u ⬝ᵥ x=0) : x=0 := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp mem
  rw [dotProduct_smul,smul_eq_mul] at zero
  rw [(mul_eq_zero.mp zero).resolve_right unit,zero_smul]

/-- Given a low-rank regular point of H outside the section vertex,
there is a point of H where the radical differential has rank at
least two. Thus its rank-one condition cuts a proper normal locus. -/
theorem lowHessian_regular_witness [Infinite k] [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A H : Submodule k (Vec k n)} (incl : A ≤ H) (height : finrank k H+1=n)
    (active : n+3 ≤ effective F+finrank k A) {p : Vec k n} (inside : p ∈ H)
    (out : p ∉ sectionVertex F H) (low : (hessian F p).rank ≤ 2)
    (regular : ∃ a ∈ A, hessian F p *ᵥ a≠0) :
    ∃ h ∈ H, 2 ≤ finrank k (A.map (hessian F h).mulVecLin) := by
  classical
  by_contra! small
  let D (x a : Vec k n) := hessian F x *ᵥ a
  have comm (x a : Vec k n) : D x a=D a x := cubicHessian_mul_swap hom x a
  have add (x z a : Vec k n) : D (x+z) a=D x a+D z a := by
    rw [comm (x+z) a,comm x a,comm z a]
    exact mulVec_add _ _ _
  obtain ⟨a₀,ha₀,nz⟩ := regular
  let g := D p a₀
  have ng : g≠0 := nz
  have line (x : Vec k n) (hx : x ∈ H) (a : Vec k n) (ha : a ∈ A) (nonzero : D x a≠0)
      (b : Vec k n) (hb : b ∈ A) : D x b ∈ k ∙ D x a :=
    imageLine_le (Nat.le_of_lt_succ (small x hx)) (Submodule.mem_map_of_mem ha) nonzero
      (Submodule.mem_map_of_mem hb)
  obtain ⟨u,hu,unit⟩ : ∃ u ∈ H, u ⬝ᵥ g ≠ 0 := by
    by_contra! vanish
    have rad := (mem_restrictedMatrixRadical (hessian F p) H a₀).mpr ⟨incl ha₀,vanish⟩
    exact ng (lowHessian_sectionRadical hom inside out low rad)
  obtain ⟨v,hv⟩ := pointHyperplane_exists H height
  let scalar (x z : Vec k n) := (dotProductEquiv k (Fin n) z).comp (hessian F x).mulVecLin
  obtain ⟨b,hb,first,last,nb⟩ := active_after_twoTests hom A active (scalar p u) (scalar v v)
  have pb : D p b=0 := line_scalar_test unit (line p inside a₀ ha₀ ng b hb) first
  obtain ⟨z,hz,bz⟩ : ∃ z ∈ H, D z b≠0 := by
    by_contra! vanish
    exact nb (symmetric_zero_on_hyperplane (hessian_isSymm F b) height hv
      (fun z hz ↦ (comm b z).trans (vanish z hz)) (by change v ⬝ᵥ D b v=0; rw [comm]; exact last))
  have common (x : Vec k n) (hx : x ∈ H) (xb : D x b≠0) (a : Vec k n) (ha : a ∈ A) : D x a ∈ k ∙ g := by
    have same : D (p+x) b = D x b := by rw [add,pb,zero_add]
    have both := line (p+x) (H.add_mem inside hx) b hb (same ▸ xb) a₀ ha₀
    rw [same,add] at both
    let J := k ∙ D x b
    have gx : g ∈ J := by
      have h := J.sub_mem both (line x hx b hb xb a₀ ha₀)
      simpa only [add_sub_cancel_right] using h
    exact imageLine_le (by rw [show J=k ∙ D x b from rfl,finrank_span_singleton xb]) gx ng (line x hx b hb xb a ha)
  have outputs (x : Vec k n) (hx : x ∈ H) (a : Vec k n) (ha : a ∈ A) : D x a ∈ k ∙ g := by
    by_cases xb : D x b=0
    · have nonzero : D (x+z) b≠0 := by rwa [add,xb,zero_add]
      have plus := common (x+z) (H.add_mem hx hz) nonzero a ha
      rw [add] at plus
      simpa only [add_sub_cancel_right] using (k ∙ g).sub_mem plus (common z hz bz a ha)
    · exact common x hx xb a ha
  obtain ⟨a,ha,au,av,nonzero⟩ := active_after_twoTests hom A active (scalar u u) (scalar v v)
  have ua : D a u=0 := (comm a u).trans (line_scalar_test unit (outputs u hu a ha) au)
  apply nonzero
  apply symmetric_zero_on_hyperplane (hessian_isSymm F a) height hv
  · intro x hx
    change D a x=0
    apply line_scalar_test unit ((comm a x) ▸ outputs x hx a ha)
    change u ⬝ᵥ hessian F a *ᵥ x=0
    rw [(hessian_isSymm F a).dotProduct_mulVec_comm,show hessian F a *ᵥ u=0 from ua,dotProduct_zero]
  · change v ⬝ᵥ D a v=0
    rw [comm]
    exact av

end DimensionGrowth
