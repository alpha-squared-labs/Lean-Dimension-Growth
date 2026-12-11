/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.AmbientSmoothCentre
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes

/-! Independent marked points of a spanning cone whose common linear
span meets the tangent space at each mark in its radial direction. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n c d : ℕ}

/-- Finite intersections of nonempty principal opens on a power of an
irreducible point set are nonempty. Freeze one vector coordinate at a
time, using primality only in the original polynomial ring. -/
theorem primeSets_simultaneousTupleNonvanishing {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (S : α → Set (Vec k n)) (prime : ∀ a, (vanishingIdeal k (S a)).IsPrime)
    (F : β → MvPolynomial (α × Fin n) k)
    (each : ∀ b, ∃ y : α → Vec k n, (∀ a, y a ∈ S a) ∧
      eval (fun t : α × Fin n ↦ y t.1 t.2) (F b) ≠ 0) :
    ∃ x : α → Vec k n, (∀ a, x a ∈ S a) ∧
      ∀ b, eval (fun t : α × Fin n ↦ x t.1 t.2) (F b) ≠ 0 := by
  classical
  let good (A : Finset α) := ∃ y : β → α → Vec k n, (∀ b a, y b a ∈ S a) ∧
    (∀ b, eval (fun t : α × Fin n ↦ y b t.1 t.2) (F b) ≠ 0) ∧
    ∀ a ∈ A, ∀ b b', y b a = y b' a
  have freeze (A : Finset α) : good A := by
    induction A using Finset.induction_on with
    | empty =>
      choose y on nz using each
      exact ⟨y,on,nz,by simp⟩
    | @insert a A fresh ih =>
      obtain ⟨y,on,nz,agree⟩ := ih
      let g (b : β) (t : α × Fin n) : Poly k n :=
        if t.1 = a then X t.2 else C (y b t.1 t.2)
      let P (b : β) := aeval (g b) (F b)
      have value (b : β) (z : Vec k n) : eval z (P b) =
          eval (fun t : α × Fin n ↦ Function.update (y b) a z t.1 t.2) (F b) := by
        change aeval z (aeval (g b) (F b)) =
          aeval (fun t : α × Fin n ↦ Function.update (y b) a z t.1 t.2) (F b)
        rw [comp_aeval_apply]
        apply congrArg (fun l : α × Fin n → k ↦ aeval l (F b))
        funext t
        by_cases h : t.1 = a <;> simp [g,h]
      have avoids (b : β) : P b ∉ vanishingIdeal k (S a) := by
        intro h
        have v := h (y b a) (on b a)
        change eval _ (P b) = 0 at v
        rw [value,Function.update_eq_self] at v
        exact nz b v
      have nonempty : ∃ z ∈ S a, eval z (∏ b, P b) ≠ 0 := by
        by_contra! h
        have : (vanishingIdeal k (S a)).IsPrime := prime a
        obtain ⟨b,_,bad⟩ := Ideal.IsPrime.prod_mem_iff.mp
          (show ∏ b, P b ∈ vanishingIdeal k (S a) from h)
        exact avoids b bad
      obtain ⟨z,hz,product⟩ := nonempty
      rw [map_prod] at product
      refine ⟨fun b ↦ Function.update (y b) a z,?_,?_,?_⟩
      · intro b j
        by_cases h : j = a <;> simp [h,hz,on]
      · intro b
        rw [←value]
        exact Finset.prod_ne_zero_iff.mp product b (Finset.mem_univ _)
      · intro j hj b b'
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp
        · have diff : j ≠ a := fun e ↦ fresh (e ▸ hj)
          simpa [diff] using agree j hj b b'
  obtain ⟨y,on,nz,agree⟩ := freeze Finset.univ
  let b₀ : β := Classical.arbitrary β
  refine ⟨y b₀,on b₀,fun b ↦ ?_⟩
  have eq : y b₀ = y b := funext fun a ↦ agree a (Finset.mem_univ _) b₀ b
  simpa only [eq] using nz b

/-- Simultaneous tests when every tuple coordinate belongs to the same set. -/
theorem primeSet_simultaneousTupleNonvanishing {S : Set (Vec k n)}
    (prime : (vanishingIdeal k S).IsPrime) {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (F : β → MvPolynomial (α × Fin n) k)
    (each : ∀ b, ∃ y : α → Vec k n, (∀ a, y a ∈ S) ∧
      eval (fun t : α × Fin n ↦ y t.1 t.2) (F b) ≠ 0) :
    ∃ x : α → Vec k n, (∀ a, x a ∈ S) ∧
      ∀ b, eval (fun t : α × Fin n ↦ x t.1 t.2) (F b) ≠ 0 :=
  primeSets_simultaneousTupleNonvanishing (fun _ ↦ S) (fun _ ↦ prime) F each

/-- At a regular point with tangent codimension c, equations and c
points of the original spanning set give an invertible normal matrix. -/
theorem spanningSet_conormalFrame {S : Set (Vec k n)} (span : Submodule.span k S = ⊤)
    (p : Vec k n) (codim : finrank k (curveConeTangent (vanishingIdeal k S) p)+c=n) :
    ∃ (f : Fin c → Poly k n) (w : Fin c → Vec k n), (∀ a, f a ∈ vanishingIdeal k S) ∧
      (∀ b, w b ∈ S) ∧ (Matrix.of fun a b ↦ (jacobian f p).mulVec (w b) a).det ≠ 0 := by
  classical
  let I := vanishingIdeal k S
  let G := (fun q : Poly k n ↦ gradientAt q p) '' (I : Set (Poly k n))
  let U := Submodule.span k G
  have ann : curveConeTangent I p = coordinateAnnihilator U := curveConeTangent_eq_gradientAnnihilator I p
  have rank : finrank k U = c := by
    change finrank k (curveConeTangent I p)+c=n at codim
    rw [ann] at codim
    have := coordinateAnnihilator_rank U
    omega
  obtain ⟨b,hb,ind⟩ : ∃ b : Fin c → Vec k n, (∀ i, b i ∈ G) ∧ LinearIndependent k b := by
    rw [←rank]
    obtain ⟨b,hb,_,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq k G
    exact ⟨b,hb,ind⟩
  choose f mf grad using hb
  let A := jacobian f p
  have rows : A.row=b := funext grad
  let E := A.mulVecLin
  have onto : Function.Surjective E := (show LinearIndependent k A.row from rows ▸ ind).mulVec_surjective
  let T := E '' S
  have image : Submodule.span k T = ⊤ := by
    change Submodule.span k (E '' S) = ⊤
    rw [←Submodule.map_span,span,Submodule.map_top,LinearMap.range_eq_top.mpr onto]
  have size : finrank k (Submodule.span k T) = c := by rw [image,finrank_top,finrank_fin_fun]
  obtain ⟨z,hz,iz⟩ : ∃ z : Fin c → Vec k c, (∀ j, z j ∈ T) ∧ LinearIndependent k z := by
    obtain ⟨z,hz,_,iz⟩ := Submodule.exists_fun_fin_finrank_span_eq k T
    let e := finCongr size.symm
    exact ⟨z ∘ e,fun j ↦ hz (e j),iz.comp e e.injective⟩
  choose w mw val using hz
  let M := Matrix.of fun a b ↦ A.mulVec (w b) a
  have col : M.col = z := funext val
  exact ⟨f,w,mf,mw,(M.isUnit_iff_isUnit_det.mp
    (Matrix.linearIndependent_col_iff_isUnit.mp (col ▸ iz))).ne_zero⟩

/-- An invertible conormal frame at one point of a principal open
produces simultaneous invertible frames at c+1 marks in that open. -/
theorem primeSet_secantDeterminants {S : Set (Vec k n)} (prime : (vanishingIdeal k S).IsPrime)
    (p : Vec k n) (on : p ∈ S) (j₀ : Fin n) (nonzero : p j₀ ≠ 0)
    (A : Poly k n) (inOpen : eval p A ≠ 0)
    (f : Fin c → Poly k n) (w : Fin c → Vec k n) (hw : ∀ b, w b ∈ S)
    (frame : (Matrix.of fun a b ↦ (jacobian f p).mulVec (w b) a).det ≠ 0) :
    ∃ x : Fin (c+1) → Vec k n, (∀ i, x i ∈ S) ∧ ∀ i, eval (x i) A ≠ 0 ∧ x i j₀ ≠ 0 ∧
      LinearIndependent k (fun b ↦ (jacobian f (x i)).mulVec (x (i.succAbove b))) := by
  classical
  let M (i : Fin (c+1)) : Mat (MvPolynomial (Fin (c+1) × Fin n) k) c :=
    Matrix.of fun a b ↦ ∑ j, rename (Prod.mk i) (pderiv j (f a)) * X (i.succAbove b,j)
  let F (i : Fin (c+1)) := rename (Prod.mk i) A * (X (i,j₀) * (M i).det)
  let N (y : Fin (c+1) → Vec k n) (i : Fin (c+1)) :=
    Matrix.of fun a b ↦ (jacobian f (y i)).mulVec (y (i.succAbove b)) a
  have value (y : Fin (c+1) → Vec k n) (i : Fin (c+1)) :
      eval (fun t : Fin (c+1) × Fin n ↦ y t.1 t.2) (F i) = eval (y i) A * (y i j₀ * (N y i).det) := by
    dsimp only [F]
    rw [map_mul,eval_rename_prod_mk,map_mul,eval_X,RingHom.map_det,RingHom.mapMatrix_apply]
    apply congrArg (eval (y i) A * ·)
    apply congrArg (y i j₀ * ·)
    apply congrArg Matrix.det
    ext a b
    simp [M,N,Matrix.map_apply,jacobian,mulVec,dotProduct,eval_rename_prod_mk]
  obtain ⟨x,hx,unit⟩ := primeSet_simultaneousTupleNonvanishing prime F (fun i ↦ by
    let y := i.insertNth (α := fun _ ↦ Vec k n) p w
    refine ⟨y,?_,?_⟩
    · intro j
      by_cases h : j = i
      · simpa [y,h] using on
      · obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq h
        simpa [y] using hw b
    · rw [value]
      simpa only [y,N,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] using
        mul_ne_zero inOpen (mul_ne_zero nonzero frame))
  refine ⟨x,hx,fun i ↦ ?_⟩
  have both := value x i ▸ unit i
  have framed := right_ne_zero_of_mul both
  exact ⟨left_ne_zero_of_mul both,left_ne_zero_of_mul framed,
    Matrix.linearIndependent_cols_of_det_ne_zero (right_ne_zero_of_mul framed)⟩

/-- A spanning irreducible cone in characteristic zero admits c+1
distinct projective directions whose common span is transverse at every
mark, where c is the codimension of the cone. -/
theorem spanningCone_transverseMarksOn [CharZero k] {S : Set (Vec k (n+1))}
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S = ⊤)
    (scale : ∀ a : k, ∀ x ∈ S, a • x ∈ S) (dim : affineDim S = d) (codim : d+c=n+1)
    {A : Poly k (n+1)} (openSet : A ∉ vanishingIdeal k S) :
    ∃ x : Fin (c+1) → Vec k (n+1), (∀ i, x i ∈ S) ∧ (∀ i, eval (x i) A ≠ 0) ∧ (∀ i, x i ≠ 0) ∧
      (∀ i j, i ≠ j → x j ∉ k ∙ x i) ∧
      ∀ i, Submodule.span k (Set.range x) ⊓ curveConeTangent (vanishingIdeal k S) (x i) ≤ k ∙ x i := by
  obtain ⟨p,hp,np,inOpen,reg⟩ := spanningSet_regularCentre prime span dim openSet
  obtain ⟨j₀,nj⟩ := Function.ne_iff.mp np
  obtain ⟨f,w,mem,hw,invert⟩ := spanningSet_conormalFrame span p (reg ▸ codim)
  obtain ⟨x,hx,active⟩ := primeSet_secantDeterminants prime p hp j₀ nj A inOpen f w hw invert
  let E (i : Fin (c+1)) := (jacobian f (x i)).mulVecLin
  have kills (i : Fin (c+1)) {v : Vec k (n+1)} (tangent : v ∈ curveConeTangent (vanishingIdeal k S) (x i)) :
      E i v = 0 := by
    ext a
    have van := (mem_curveConeTangent ..).mp tangent _ (mem a)
    rw [eval_polar_eq_dot_gradient] at van
    exact (dotProduct_comm _ _).trans van
  have radial (i) : E i (x i) = 0 := kills i (conePoint_mem_tangent scale (hx i))
  have independent (i) : LinearIndependent k (fun b ↦ E i (x (i.succAbove b))) := (active i).2.2
  refine ⟨x,hx,fun i ↦ (active i).1,fun i h ↦ (active i).2.1 (congrFun h j₀),?_,?_⟩
  · intro i j diff collinear
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq diff.symm
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp collinear
    exact (independent i).ne_zero b (by rw [←eq,map_smul,radial,smul_zero])
  · rintro i v ⟨hv,ht⟩
    obtain ⟨a,eq⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hv
    rw [Fin.sum_univ_succAbove _ i] at eq
    have rel := congrArg (E i) eq
    simp only [map_add,map_smul,map_sum,radial,smul_zero,zero_add,kills i ht] at rel
    have zero := Fintype.linearIndependent_iff.mp (independent i) _ rel
    simp only [zero,zero_smul,Finset.sum_const_zero,add_zero] at eq
    exact Submodule.mem_span_singleton.mpr ⟨a i,eq⟩

/-- The same marked transverse span on the whole cone. -/
theorem spanningCone_transverseMarks [CharZero k] {S : Set (Vec k (n+1))}
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S = ⊤)
    (scale : ∀ a : k, ∀ x ∈ S, a • x ∈ S) (dim : affineDim S = d) (codim : d+c=n+1) :
    ∃ x : Fin (c+1) → Vec k (n+1), (∀ i, x i ∈ S) ∧ (∀ i, x i ≠ 0) ∧
      (∀ i j, i ≠ j → x j ∉ k ∙ x i) ∧
      ∀ i, Submodule.span k (Set.range x) ⊓ curveConeTangent (vanishingIdeal k S) (x i) ≤ k ∙ x i := by
  obtain ⟨x,hx,_,nz,diff,cross⟩ := spanningCone_transverseMarksOn prime span scale dim codim
    (A:=1) prime.one_notMem
  exact ⟨x,hx,nz,diff,cross⟩

end DimensionGrowth
