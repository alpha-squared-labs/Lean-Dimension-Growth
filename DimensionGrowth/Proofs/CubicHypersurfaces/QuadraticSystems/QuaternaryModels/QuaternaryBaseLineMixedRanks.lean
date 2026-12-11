/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryBaseLineBilinear
import all DimensionGrowth.Proofs.Algebra.LinearAlgebra.ThreeSpaceLinearDirections
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The four-by-two matrix of mixed columns has linear entries in a
binary parameter. If every two-by-two minor vanishes, it has a common
binary kernel or takes values in a single output line. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.QuaternaryBaseFrame
variable {k : Type} [Field k] {f : ℕ} {M : NormalForms k 4 f}

@[expose] def segreLeftMap (y : Vec k 2) : Vec k 2 →ₗ[k] Vec k 4 where
  toFun x := binarySegre x y
  map_add' a b := by funext i; fin_cases i <;> simp [binarySegre,add_mul]
  map_smul' c a := by funext i; fin_cases i <;> simp [binarySegre] <;> ring

private def entry (D : QuaternaryBaseFrame M) (i : Fin f) (j : Fin 2) : Poly k 2 :=
  functionalPolynomial ((LinearMap.proj i).comp (D.mixed.comp (segreLeftMap (Pi.single j 1))))

private theorem entry_eval (D : QuaternaryBaseFrame M) (x : Vec k 2) (i : Fin f) (j : Fin 2) :
    eval x (D.entry i j)=(D.columns x).toMatrix' i j := eval_functionalPolynomial _ x

private theorem entry_hom (D : QuaternaryBaseFrame M) (i j) : (D.entry i j).IsHomogeneous 1 :=
  functionalPolynomial_hom _

def mixedMinor (D : QuaternaryBaseFrame M) (i h : Fin f) (j l : Fin 2) : Poly k 2 :=
  D.entry i j*D.entry h l-D.entry h j*D.entry i l

theorem rank_of_mixedMinor (D : QuaternaryBaseFrame M) {x : Vec k 2} {i h : Fin f} {j l : Fin 2}
    (nz : eval x (D.mixedMinor i h j l)≠0) : finrank k (D.columns x).range=2 := by
  let A := (D.columns x).toMatrix'
  have cap := A.rank_le_card_width
  have nd : (A.submatrix ![i,h] ![j,l]).det≠0 := by
    rw [det_fin_two]
    simpa [mixedMinor,entry_eval,A,mul_comm] using nz
  have lo : 2≤A.rank := by
    simpa only [rank_of_det_ne_zero nd,Fintype.card_fin] using A.rank_submatrix_le ![i,h] ![j,l]
  have rank : A.rank=2 := Nat.le_antisymm cap lo
  rw [←finrank_range_mulVecLin,show A.mulVecLin=D.columns x from LinearMap.mulVecLin_toMatrix' _] at rank
  exact rank

/-- A two-column pencil whose linear entries have vanishing maximal minors
has a common output line or a common kernel direction. -/
theorem binaryLinearPencil_dichotomy {d : ℕ} (A : Vec k d → Vec k 2 →ₗ[k] Vec k f)
    (G : Fin f → Fin 2 → Poly k d) (hom : ∀ i j,(G i j).IsHomogeneous 1)
    (val : ∀ x i j,eval x (G i j)=(A x).toMatrix' i j)
    (det : ∀ h i l j,G h l*G i j=G i l*G h j) :
    (∃ w : Vec k f,w≠0 ∧ ∀ x y,A x y∈k ∙ w) ∨
    (∃ y : Vec k 2,y≠0 ∧ ∀ x,A x y=0) := by
  classical
  have read (x : Vec k d) (y : Vec k 2) (i : Fin f) : A x y i=∑ j,eval x (G i j)*y j := by
    rw [←(A x).toMatrix'_mulVec]; simp only [val,mulVec,dotProduct]
  by_cases any : ∃ h l,G h l≠0
  · obtain ⟨h,l,nonzero⟩ := any
    have deg := (hom h l).totalDegree nonzero
    have prime : Prime (G h l) := (irreducible_of_totalDegree_eq_one deg (by
      intro c hc; apply isUnit_iff_ne_zero.mpr
      rintro rfl; exact nonzero (MvPolynomial.ext _ 0 fun t ↦ by simpa using hc t))).prime
    have factors (i j) : G h l∣G i l ∨ G h l∣G h j := prime.dvd_or_dvd ⟨G i j,(det h i l j).symm⟩
    by_cases fixed : ∀ i,G h l∣G i l
    · choose w form using fun i ↦ scalar_of_linear_divisor deg nonzero (hom i l).totalDegree_le (fixed i)
      change ∀ i,G i l=C (w i)*G h l at form
      have eq (i j) : G i j=C (w i)*G h j := mul_left_cancel₀ nonzero (by rw [det,form]; ring)
      refine Or.inl ⟨w,fun zero ↦ nonzero (by simpa [zero] using form h),fun x y ↦ ?_⟩
      refine Submodule.mem_span_singleton.mpr ⟨∑ j,eval x (G h j)*y j,?_⟩
      funext i
      rw [read]
      simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [eq i j,map_mul,eval_C]; ring
    · obtain ⟨i,nd⟩ := not_forall.mp fixed
      choose v form using fun j ↦ scalar_of_linear_divisor deg nonzero (hom h j).totalDegree_le
        ((factors i j).resolve_left nd)
      change ∀ j,G h j=C (v j)*G h l at form
      have eq (i j) : G i j=G i l*C (v j) := mul_left_cancel₀ nonzero (by rw [det,form]; ring)
      have nv : v≠0 := fun zero ↦ nonzero (by simpa [zero] using form l)
      let y : Vec k 2 := ![v 1,-v 0]
      have ny : y≠0 := by
        intro zero; apply nv
        have u : v 1=0 := congrFun zero 0
        have w : -v 0=0 := congrFun zero 1
        funext j; fin_cases j <;> first | exact neg_eq_zero.mp w | exact u
      refine Or.inr ⟨y,ny,fun x ↦ funext fun i ↦ ?_⟩
      rw [read,Fin.sum_univ_two,eq i 0,eq i 1]
      simp [y]; ring
  · push Not at any
    refine Or.inr ⟨![1,0],fun h ↦ one_ne_zero (congrFun h 0),fun x ↦ funext fun i ↦ ?_⟩
    rw [read]; simp [any]

/-- Rank-one pencils of mixed columns have a fixed direction on at
least one side, including the zero pencil. -/
theorem mixedMinor_dichotomy (D : QuaternaryBaseFrame M)
    (small : ∀ i h j l,D.mixedMinor i h j l=0) :
    (∃ w : Vec k f,w≠0 ∧ ∀ x y,D.columns x y∈k ∙ w) ∨
    (∃ y : Vec k 2,y≠0 ∧ ∀ x,D.columns x y=0) :=
  binaryLinearPencil_dichotomy D.columns D.entry D.entry_hom D.entry_eval
    fun h i l j ↦ sub_eq_zero.mp (small h i l j)

/-- Differential in the two directions transverse to the marked base line. -/
@[expose] def transverse (D : QuaternaryBaseFrame M) (z : Vec k 2) : Vec k 2 →ₗ[k] Vec k f :=
  D.mixed.comp (segreLeftMap z)

theorem transverse_apply (D : QuaternaryBaseFrame M) (z x : Vec k 2) :
    D.transverse z x=D.columns x z := rfl

/-- A nonzero common binary kernel gives a common vertex of the
quadrics in the actual normal-coordinate source. -/
theorem commonKernel_vertex [Infinite k] (D : QuaternaryBaseFrame M) (y : Vec k 2)
    (kernel : ∀ x,D.columns x y=0) : ∀ i,D.source (0,y)∈vertex (M.outputs i) := by
  intro i
  change polar (M.outputs i) (D.source (0,y))=0
  apply MvPolynomial.funext
  intro z
  obtain ⟨⟨x,u⟩,rfl⟩ := D.source.surjective z
  obtain ⟨q,ev,slope⟩ := affineLine_polar_evaluation (M.outputs i) (D.source (x,u)) (D.source (0,y))
  have const : q=Polynomial.C (eval (D.source (x,u)) (M.outputs i)) := Polynomial.funext fun c ↦ by
    rw [ev,Polynomial.eval_C,←map_smul,←map_add]
    change M.mapValue (D.source (x+c • (0 : Vec k 2),u+c • y)) i=M.mapValue (D.source (x,u)) i
    rw [smul_zero,add_zero,D.split_columns,D.split_columns x u,map_add,map_smul,kernel,smul_zero,add_zero]
  simpa [const] using (slope 0).symm

end DimensionGrowth.QuaternaryBaseFrame
