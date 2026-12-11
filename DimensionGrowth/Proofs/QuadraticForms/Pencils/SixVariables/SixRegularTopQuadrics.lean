/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TransverseQuadricIrreducibility
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilRadicalRanks
import Mathlib.Combinatorics.Nullstellensatz
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Units

/-! The two transverse quadratic intersections for the top group of a
regular six-variable pencil. The displacement equations admit arbitrary
affine corrections, even above a singular parameter of the pencil. -/
public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k] {n : ℕ}

private theorem quadraticTop {Q L : Poly k n} (hom : Q.IsHomogeneous 2)
    (low : L.totalDegree≤1) : homogeneousComponent 2 (Q+L)=Q := by
  rw [map_add,homogeneousComponent_eq_self hom,homogeneousComponent_eq_zero 2 L (by omega),add_zero]

private theorem quadraticDegree {Q L : Poly k n} (hom : Q.IsHomogeneous 2)
    (nz : Q≠0) (low : L.totalDegree≤1) : (Q+L).totalDegree=2 := by
  apply le_antisymm ((totalDegree_add ..).trans (max_le hom.totalDegree_le (by omega)))
  by_contra! lt
  exact nz ((quadraticTop hom low).symm.trans (homogeneousComponent_eq_zero _ _ lt))

private theorem affineQuadric_irreducible {Q L : Poly k n} (hom : Q.IsHomogeneous 2)
    (irr : Irreducible Q) (low : L.totalDegree≤1) : Irreducible (Q+L) := by
  have degree := quadraticDegree hom irr.ne_zero low
  have nz : Q+L≠0 := by intro h; rw [h,totalDegree_zero] at degree; contradiction
  refine ⟨fun u ↦ by have := (isUnit_iff_totalDegree_eq_zero nz).mp u; omega,?_⟩
  intro a b factor
  by_contra! nonunits
  have prod : a*b≠0 := factor ▸ nz
  have na := left_ne_zero_of_mul prod
  have nb := right_ne_zero_of_mul prod
  have da : a.totalDegree≠0 := fun z ↦ nonunits.1 ((isUnit_iff_totalDegree_eq_zero na).mpr z)
  have db : b.totalDegree≠0 := fun z ↦ nonunits.2 ((isUnit_iff_totalDegree_eq_zero nb).mpr z)
  rw [factor,totalDegree_mul_of_isDomain na nb] at degree
  obtain ⟨z,_,aff⟩ := affine_linear_of_degree_one b (by omega)
  have lin : (linForm z).IsHomogeneous 1 := (homogeneousSubmodule (Fin n) k 1).sum_mem
    fun i _ ↦ (isHomogeneous_X k i).C_mul _
  have top := congrArg (homogeneousComponent 2) factor
  rw [quadraticTop hom low,aff,mul_add,map_add,component_mul_form (isHomogeneous_C _ _),
    component_mul_form lin] at top
  simp only [Nat.zero_le,ite_true,Nat.sub_zero,homogeneousComponent_eq_zero 2 a (by omega),
    zero_mul,zero_add,Nat.reduceLeDiff,Nat.reduceSub] at top
  have positive {f : Poly k n} (h : f.IsHomogeneous 1) (hf : f≠0) : ¬IsUnit f := by
    intro u
    have := (isUnit_iff_totalDegree_eq_zero hf).mp u
    have := h.totalDegree hf
    omega
  have nonzero := top ▸ irr.ne_zero
  exact (irr.isUnit_or_isUnit top).elim
    (positive (homogeneousComponent_mem 1 a) (left_ne_zero_of_mul nonzero))
    (positive lin (right_ne_zero_of_mul nonzero))

private theorem symmetricMatrix_of_quad [NeZero (2:k)] {A B : Mat k n} (sa : A.IsSymm)
    (sb : B.IsSymm) {c : k} (eq : ∀ x,quad B x=c*quad A x) : B=c • A := by
  have bil (v w : Vec k n) : dot v (B *ᵥ w)=c*dot v (A *ᵥ w) := by
    have first := Pencil.quad_expand B sb v w 1
    have second := Pencil.quad_expand A sa v w 1
    simp only [one_smul,one_pow,one_mul,mul_one] at first second
    rw [eq,eq,eq] at first
    apply mul_left_cancel₀ (NeZero.ne (2:k))
    linear_combination c*second - first
  ext i j
  simpa [dot,Pi.single_apply,ite_mul,smul_eq_mul] using bil (Pi.single i 1) (Pi.single j 1)

/-- A pair of nonproportional symmetric quadrics of rank at least three
cuts the six coordinates down to dimension at most four, with any two
affine corrections of the quadratic equations. -/
theorem properAffineQuadrics [Infinite k] [NeZero (2:k)] (A B : Mat k 6)
    (sa : A.IsSymm) (sb : B.IsSymm) (ra : 3≤A.rank) (rb : 3≤B.rank)
    (ind : ∀ c : k,B≠c • A) (L M : Poly k 6) (dl : L.totalDegree≤1) (dm : M.totalDegree≤1) :
    dimAtMost {x : Vec k 6 | quad A x + eval x L=0 ∧ quad B x + eval x M=0} 4 := by
  let f := flagFrameQuadric A + L
  let g := flagFrameQuadric B + M
  have ir {T : Mat k 6} (sym : T.IsSymm) (rank : 3≤T.rank) :
      Irreducible (flagFrameQuadric T) :=
    quadric_irreducible_of_effective (flagFrameQuadric_homogeneous T) (by rwa [flagFrameQuadric_effective _ sym])
  have fi := affineQuadric_irreducible (flagFrameQuadric_homogeneous A) (ir sa ra) dl
  have gi := affineQuadric_irreducible (flagFrameQuadric_homogeneous B) (ir sb rb) dm
  have cop : ¬ f∣g := by
    rintro ⟨a,fac⟩
    have unit := (gi.isUnit_or_isUnit fac).resolve_left fi.not_isUnit
    have na := unit.ne_zero
    have ca := totalDegree_eq_zero_iff_eq_C.mp ((isUnit_iff_totalDegree_eq_zero na).mp unit)
    have eq : g=a.coeff 0 • f := by rw [fac,smul_eq_C_mul,←ca,mul_comm]
    have top := congrArg (homogeneousComponent 2) eq
    rw [map_smul,quadraticTop (flagFrameQuadric_homogeneous A) dl,
      quadraticTop (flagFrameQuadric_homogeneous B) dm] at top
    apply ind (a.coeff 0)
    apply symmetricMatrix_of_quad sa sb
    intro x
    simpa only [smul_eq_C_mul,map_mul,eval_C,flagFrameQuadric_eval] using congrArg (eval x) top
  let S := {x : Vec k 6 | quad A x + eval x L=0 ∧ quad B x + eval x M=0}
  rcases Set.eq_empty_or_nonempty S with empty|present
  · exact Or.inl empty
  obtain ⟨d,dim,le⟩ := properIntersection_dimension f g fi cop S present
    (fun _ h ↦ by simpa only [f,map_add,flagFrameQuadric_eval] using h.1)
    (fun _ h ↦ by simpa only [g,map_add,flagFrameQuadric_eval] using h.2)
  exact Or.inr ⟨d,dim,by exact_mod_cast (show d≤4 by omega)⟩

/-- Two independent regular parameters can be chosen in the square of any
fixed grid with at least eight elements. This also works over finite fields. -/
theorem regularDirections_grid (P : Pencil k 6) (reg : P.regular) (G : Finset k)
    (size : 8≤G.card) : ∃ t u : Vec k 2, (∀ i,t i∈G) ∧ (∀ i,u i∈G) ∧
      (P.matrix t).det≠0 ∧ (P.matrix u).det≠0 ∧ t 0*u 1-t 1*u 0≠0 := by
  classical
  have pick {f : Poly k 2} (nz : f≠0) (low : f.totalDegree≤7) :
      ∃ v : Vec k 2,(∀ i,v i∈G) ∧ eval v f≠0 := by
    obtain ⟨a,ha,bound⟩ := f.support.exists_max_image (fun a ↦ a.degree) (support_nonempty.mpr nz)
    have deg : f.totalDegree=a.degree := le_antisymm
      (Finset.sup_le fun b hb ↦ bound b hb) (le_totalDegree ha)
    exact combinatorial_nullstellensatz_exists_eval_ne_zero f a (mem_support_iff.mp ha) deg
      (fun _ ↦ G) (fun i ↦ by have := Finsupp.le_degree i a; omega)
  let D := (pencilPolynomial P).det
  have nd : D≠0 := determinant_nonzero P reg
  have dd : D.totalDegree≤6 := (determinant_homogeneous P).totalDegree_le
  obtain ⟨t,tg,rt⟩ := pick nd (by omega)
  have rt' : (P.matrix t).det≠0 := by rwa [←determinant_eval]
  let L : Poly k 2 := C (t 0)*X 1-C (t 1)*X 0
  have ev (v : Vec k 2) : eval v L=t 0*v 1-t 1*v 0 := by simp [L]
  have nl : L≠0 := by
    intro zero
    have e₀ := ev ![1,0]
    have e₁ := ev ![0,1]
    simp [zero] at e₀ e₁
    apply rt'
    simp [Pencil.matrix,e₀,e₁.symm]
  have ld : L.totalDegree≤1 := ((isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)).totalDegree_le
  obtain ⟨u,ug,good⟩ := pick (mul_ne_zero nd nl)
    ((totalDegree_mul D L).trans (by omega))
  rw [map_mul,ev] at good
  exact ⟨t,u,tg,ug,rt',by rw [←determinant_eval]; exact left_ne_zero_of_mul good,
    right_ne_zero_of_mul good⟩

private theorem pencilMatrices_independent (P : Pencil k 6) (rank : P.minRank 3)
    {t u : Vec k 2} (ind : t 0*u 1-t 1*u 0≠0) (c : k) : P.matrix u≠c • P.matrix t := by
  intro eq
  let v := u+(-c) • t
  have nv : v≠0 := by
    intro zero
    have a := congrFun zero 0
    have b := congrFun zero 1
    simp [v] at a b
    apply ind
    linear_combination t 0*b - t 1*a
  have bound := rank v nv
  rw [show P.matrix v=0 by rw [show v=u+(-c) • t from rfl,P.matrix_add_smul,eq,neg_smul,add_neg_cancel],
    Matrix.rank_zero] at bound
  omega

private theorem inverseMatrices_independent (A B : Mat k 6) (da : A.det≠0) (db : B.det≠0)
    (ind : ∀ c : k, B≠c • A) (c : k) : B⁻¹≠c • A⁻¹ := by
  intro eq
  have nb : B⁻¹.det≠0 := by rw [Matrix.det_nonsing_inv]; simpa using db
  have nc : c≠0 := by rintro rfl; simp [eq] at nb
  let := invertibleOfNonzero nc
  have dbl (T : Mat k 6) (unit : T.det≠0) : T⁻¹⁻¹=T :=
    T.nonsing_inv_nonsing_inv (isUnit_iff_ne_zero.mpr unit)
  apply ind c⁻¹
  have ai : IsUnit A⁻¹.det := by rw [Matrix.det_nonsing_inv]; simpa using isUnit_iff_ne_zero.mpr da
  simpa only [dbl B db,Matrix.inv_smul _ c ai,invOf_eq_inv,dbl A da] using congrArg Inv.inv eq

/-- The frequency and fixed-parameter displacement intersections for the
same two regular directions. No condition is imposed on the lower degree
terms of the displacement equations beyond their affineness. -/
theorem regularPencil_topIntersections [Infinite k] [NeZero (2:k)] (P : Pencil k 6)
    (rank : P.minRank 3) (t u : Vec k 2) (dt : (P.matrix t).det≠0) (du : (P.matrix u).det≠0)
    (ind : t 0*u 1-t 1*u 0≠0) (L M : Poly k 6) (dl : L.totalDegree≤1) (dm : M.totalDegree≤1) :
    dimAtMost {v : Vec k 6 | quad (P.matrix t)⁻¹ v=0 ∧ quad (P.matrix u)⁻¹ v=0} 4 ∧
    dimAtMost {d : Vec k 6 | quad (P.matrix t) d + eval d L=0 ∧ quad (P.matrix u) d + eval d M=0} 4 := by
  have sym (a : Vec k 2) : (P.matrix a).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  have high (A : Mat k 6) (d : A.det≠0) : 3≤A.rank := by
    rw [A.rank_of_isUnit (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr d))]
    decide
  have hi (A : Mat k 6) (d : A.det≠0) : 3≤A⁻¹.rank :=
    high _ (by rw [Matrix.det_nonsing_inv]; simpa using d)
  have direct := pencilMatrices_independent P rank ind
  refine ⟨?_,properAffineQuadrics _ _ (sym t) (sym u) (high _ dt) (high _ du) direct L M dl dm⟩
  simpa only [map_zero,add_zero] using properAffineQuadrics _ _ (sym t).inv (sym u).inv
    (hi _ dt) (hi _ du) (inverseMatrices_independent _ _ dt du direct) 0 0 (by simp) (by simp)

end DimensionGrowth.SixRegular
