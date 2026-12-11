/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SecantFrameTests
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannChartHeights
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ContainedSpacePluckerIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
import Mathlib.Algebra.MvPolynomial.Funext

/-! In any prescribed open of a Grassmann graph chart, a complementary
secant plane has a basis of points from the given integral cone. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {c n s d : ℕ}

private theorem minor_row_add (y : Fin (c+1) → Vec k n) (i : Fin (c+1)) (z v : Vec k n)
    (hv : v∈Submodule.span k (Set.range (y ∘ i.succAbove))) (cols : Fin (c+1) → Fin n) :
    rowMinor (Matrix.of (Function.update y i (z+v))) cols=rowMinor (Matrix.of (Function.update y i z)) cols := by
  let B := (Matrix.of y).submatrix id cols
  let T : Vec k n →ₗ[k] k :=
    { toFun := fun b ↦ (B.updateRow i (b ∘ cols)).det
      map_add' := fun _ _ ↦ Matrix.det_updateRow_add ..
      map_smul' := fun _ _ ↦ Matrix.det_updateRow_smul .. }
  have incl : Submodule.span k (Set.range (y ∘ i.succAbove))≤T.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact B.det_updateRow_eq_zero (i.succAbove_ne a)
  have ev (b : Vec k n) : rowMinor (Matrix.of (Function.update y i b)) cols=T b := by
    apply congrArg Matrix.det
    ext a j
    by_cases h : a=i <;> simp [B,Matrix.updateRow_apply,h]
  rw [ev,ev,map_add,show T v=0 from incl hv,add_zero]

private theorem reconstruct_frame (e : Fin (c+1) ⊕ Fin s ≃ Fin n) (Y : Matrix (Fin (c+1)) (Fin n) k)
    (pivot : IsUnit (Y.submatrix id (e ∘ Sum.inl)).det) :
    Y=(Y.submatrix id (e ∘ Sum.inl))*containedSpaceFrame e (grassmannChartCoordinates e Y) := by
  let P := Y.submatrix id (e ∘ Sum.inl)
  let N := Y.submatrix id (e ∘ Sum.inr)
  ext i j
  obtain ⟨j,rfl⟩ := e.surjective j
  cases j with
  | inl j => simp [containedSpaceFrame,Matrix.mul_apply,Matrix.one_apply,mul_ite]
  | inr j =>
    have eq := congrArg (fun M : Matrix (Fin (c+1)) (Fin s) k ↦ M i j) (P.mul_nonsing_inv_cancel_left N pivot)
    have entry (a : Fin (c+1)) : grassmannChartCoordinates e Y (finProdFinEquiv (a,j))=(P⁻¹*N) a j := by
      dsimp only [grassmannChartCoordinates]
      rw [Equiv.symm_apply_apply]
    simpa only [Matrix.mul_apply,containedSpaceFrame,Matrix.of_apply,Function.comp_apply,
      Equiv.symm_apply_apply,Sum.elim_inr,entry,P,N,Matrix.submatrix_apply,id_eq] using eq.symm

private theorem grassmannInvariantTest (e : Fin (c+1) ⊕ Fin s ≃ Fin n) (A : Poly k ((c+1)*s)) :
    ∃ F : MvPolynomial (Fin (c+1) × Fin n) k,
      (∀ (y : Fin (c+1) → Vec k n) (i : Fin (c+1)) (z v : Vec k n),
        v∈Submodule.span k (Set.range (y ∘ i.succAbove)) →
        eval (secantFrameEntries (Function.update y i (z+v))) F=eval (secantFrameEntries (Function.update y i z)) F) ∧
      ∀ y : Fin (c+1) → Vec k n, eval (secantFrameEntries y) F≠0 ↔
        ∃ (W : Vec k ((c+1)*s)) (P : Mat k (c+1)), eval W A≠0 ∧ P.det≠0 ∧
          Matrix.of y=P*containedSpaceFrame e W := by
  classical
  let cols := grassmannChartEntryColumns e
  let Xs : Matrix (Fin (c+1)) (Fin n) (MvPolynomial (Fin (c+1) × Fin n) k) := Matrix.of fun i j ↦ X (i,j)
  let minors (Y : Matrix (Fin (c+1)) (Fin n) k) := rowMinor Y ∘ cols
  let H := homogenized A A.totalDegree
  let F := rowMinor Xs (cols 0)*aeval (rowMinor Xs ∘ cols) H
  have value (y : Fin (c+1) → Vec k n) : eval (secantFrameEntries y) F=
      minors (Matrix.of y) 0*eval (minors (Matrix.of y)) H := by
    have eq : Xs.map (eval (secantFrameEntries y))=Matrix.of y := by ext; simp [Xs,secantFrameEntries]
    have evalMinor (l) : eval (secantFrameEntries y) (rowMinor Xs (cols l))=minors (Matrix.of y) l := by
      rw [←rowMinor_map,eq]; rfl
    rw [show F=_*_ from rfl,map_mul,evalMinor]
    congr 1
    change aeval (R:=k) _ (aeval _ H)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    exact congrArg (fun q ↦ eval q H) (funext evalMinor)
  have norm (W : Vec k ((c+1)*s)) : minors (containedSpaceFrame e W)=Fin.cons 1 W :=
    grassmannChartMinor_entries e W
  have scaled (P : Mat k (c+1)) (W : Vec k ((c+1)*s)) :
      minors (P*containedSpaceFrame e W)=P.det • Fin.cons 1 W := by
    funext l
    change rowMinor (P*containedSpaceFrame e W) (cols l)=P.det * Fin.cons (α:=fun _ ↦ k) 1 W l
    exact (rowMinor_mul_left ..).trans (congrArg (P.det*·) (congrFun (norm W) l))
  refine ⟨F,fun y i z v hv ↦ ?_,fun y ↦ ?_⟩
  · rw [value,value]
    have eq := funext (fun l ↦ minor_row_add y i z v hv (cols l))
    change minors _=minors _ at eq
    rw [eq]
  · let Y := Matrix.of y
    have factorValue (P : Mat k (c+1)) (W : Vec k ((c+1)*s)) (eq : Y=P*containedSpaceFrame e W) :
        eval (secantFrameEntries y) F=P.det*(P.det^A.totalDegree*eval W A) := by
      rw [value,show Matrix.of y=Y from rfl,eq,scaled,(homogenized_homogeneous ..).eval_smul,
        homogenized_atOne _ le_rfl,Pi.smul_apply,Fin.cons_zero,smul_eq_mul,mul_one]
    constructor
    · intro good
      let P := Y.submatrix id (e ∘ Sum.inl)
      let W := grassmannChartCoordinates e Y
      have pivot : P.det≠0 := left_ne_zero_of_mul (value y ▸ good)
      have factor := reconstruct_frame e Y pivot.isUnit
      rw [factorValue P W factor] at good
      exact ⟨W,P,right_ne_zero_of_mul (right_ne_zero_of_mul good),pivot,factor⟩
    · rintro ⟨W,P,hit,hp,factor⟩
      rw [factorValue P W factor]
      exact mul_ne_zero hp (mul_ne_zero (pow_ne_zero _ hp) hit)

/-- The polynomial test evaluates on all ordered frames, and is
nonzero precisely when their row span belongs to the specified open. -/
theorem grassmannFrame_openTest (e : Fin (c+1) ⊕ Fin s ≃ Fin n) (A : Poly k ((c+1)*s)) :
    ∃ F : MvPolynomial (Fin (c+1) × Fin n) k, ∀ y : Fin (c+1) → Vec k n, eval (secantFrameEntries y) F≠0 ↔
      ∃ W, eval W A≠0 ∧ Submodule.span k (Set.range y)=(chartSectionMap e W).range := by
  classical
  obtain ⟨F,_,test⟩ := grassmannInvariantTest e A
  refine ⟨F,fun y ↦ (test y).trans ?_⟩
  have spanOf (W : Vec k ((c+1)*s)) (P : Mat k (c+1)) (row : ∀ i, y i=chartSectionMap e W (P.row i)) :
      (Submodule.span k (Set.range P.row)).map (chartSectionMap e W)=Submodule.span k (Set.range y) := by
    rw [Submodule.map_span,←Set.range_comp]
    exact congrArg (fun z : Fin (c+1) → Vec k n ↦ Submodule.span k (Set.range z)) (funext (fun i ↦ (row i).symm))
  constructor
  · rintro ⟨W,P,hit,unit,factor⟩
    have row (i) : y i=chartSectionMap e W (P.row i) :=
      (congrArg (fun M ↦ Matrix.row M i) factor).trans (containedSpaceFrame_value ..)
    have full : Submodule.span k (Set.range P.row)=⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card (Matrix.linearIndependent_rows_of_det_ne_zero unit),Fintype.card_fin,finrank_fin_fun])
    exact ⟨W,hit,by rw [←spanOf W P row,full,Submodule.map_top]⟩
  · rintro ⟨W,hit,spans⟩
    let L := chartSectionMap e W
    obtain ⟨z,hz⟩ : ∃ z : Fin (c+1) → Vec k (c+1), ∀ i,L (z i)=y i := by
      choose z hz using fun i ↦ (show y i∈L.range from spans ▸ Submodule.subset_span (Set.mem_range_self i))
      exact ⟨z,hz⟩
    let P := Matrix.of z
    have full : Submodule.span k (Set.range P.row)=⊤ := Submodule.map_injective_of_injective
      (chartSectionMap_injective e W) ((spanOf W P (fun i ↦ (hz i).symm)).trans (spans.trans (Submodule.map_top _).symm))
    have indep : LinearIndependent k P.row := linearIndependent_of_top_le_span_of_card_eq_finrank full.ge (by simp)
    refine ⟨W,P,hit,(Matrix.isUnit_iff_isUnit_det P).mp (Matrix.linearIndependent_row_iff_isUnit.mp indep) |>.ne_zero,?_⟩
    ext i j
    exact congrFun ((hz i).symm.trans (containedSpaceFrame_value e W (P.row i)).symm) j

/-- The basis is given in the original pivot coordinates. In
particular every ambient component containing the set has a spanning
section on the same graph. -/
theorem spanningSecant_inOpen [CharZero k] {Z : Set (Vec k n)}
    (prime : (vanishingIdeal k Z).IsPrime) (span : Submodule.span k Z=⊤)
    (dim : affineDim Z=d) (size : d+c=n)
    (e : Fin (c+1) ⊕ Fin s ≃ Fin n) (A : Poly k ((c+1)*s)) (nz : A≠0) :
    ∃ (W : Vec k ((c+1)*s)) (Y : Mat k (c+1)), eval W A≠0 ∧ Y.det≠0 ∧
      ∀ i, chartSectionMap e W (Y.row i)∈Z := by
  classical
  obtain ⟨F,invariant,test⟩ := grassmannInvariantTest e A
  obtain ⟨W₀,hit⟩ : ∃ W : Vec k ((c+1)*s), eval W A≠0 := by
    by_contra! h
    exact nz (MvPolynomial.funext fun x ↦ (h x).trans (map_zero _).symm)
  let y₀ (i : Fin (c+1)) (j : Fin n) := containedSpaceFrame e W₀ i j
  have start : eval (secantFrameEntries y₀) F≠0 :=
    (test y₀).mpr ⟨W₀,1,hit,by simp,(Matrix.one_mul _).symm⟩
  obtain ⟨y,on,active⟩ := primeSet_secantFrameTest prime span dim size F ⟨y₀,start⟩ invariant
  obtain ⟨W,P,keep,pivot,factor⟩ := (test y).mp active
  refine ⟨W,P,keep,pivot,fun i ↦ ?_⟩
  have row : y i=chartSectionMap e W (P.row i) :=
    (congrArg (fun M ↦ Matrix.row M i) factor).trans (containedSpaceFrame_value ..)
  exact row ▸ on i

end DimensionGrowth
