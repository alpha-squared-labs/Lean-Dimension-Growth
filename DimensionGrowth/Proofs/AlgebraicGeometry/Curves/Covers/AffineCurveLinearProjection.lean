/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.CurveLinearSections
import Mathlib.Tactic

/-! A bounded finite birational projection of a projective curve to a
plane which preserves a prescribed affine chart. Both nonconstant rows
have integer entries bounded by the degree. -/

public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

private theorem chartBoundary_avoidingRow {k : Type} [Field k] [CharZero k] {n δ : ℕ}
    (I : Ideal (Poly k n)) (hi : IsProjectiveIdeal I) (degree : DimDegree I 1 δ)
    (h : Fin n) (proper : X h∉I) :
    ∃ r : Fin n → ℤ, (∀ j,(r j).natAbs≤δ) ∧ ∀ x∈zeroLocus k I, x h=0 →
      eval x (linForm (fun i ↦ (r i:k)))=0 → x=0 := by
  let S := idealPoints I ∩ hypersurface (X h)
  obtain ⟨fin,budget⟩ := curve_proper_linear_cut I hi degree _ (isHomogeneous_X _ _) proper
  let e := fin.toFinset.equivFin.symm
  have card : fin.toFinset.card≤δ := (Set.ncard_eq_toFinset_card S fin).symm.trans_le budget
  obtain ⟨r,small,avoid⟩ := bounded_integer_row (fun i ↦ (e i).val.rep) (fun i ↦ (e i).val.rep_ne_zero) card
  refine ⟨r,small,fun x on boundary vanish ↦ ?_⟩
  by_contra nz
  let p := Projectivization.mk k x nz
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep k x nz
  have rep : (a:k) • x=p.rep := ha
  have hp : p∈S := ⟨show p.rep ∈ zeroLocus k I from rep ▸ homogeneous_zeroLocus_smul I hi.1 on (a:k),by
    change eval p.rep (X h)=0
    rw [eval_X,←rep,Pi.smul_apply,boundary,smul_zero]⟩
  let q : fin.toFinset := ⟨p,fin.mem_toFinset.mpr hp⟩
  have test := avoid (e.symm q)
  rw [e.apply_symm_apply] at test
  apply test
  change eval p.rep _=0
  have hom : (linForm (fun i ↦ (r i:k))).IsHomogeneous 1 :=
    (homogeneousSubmodule (Fin n) k 1).sum_mem fun i _ ↦ (isHomogeneous_X k i).C_mul _
  rw [←rep,hom.eval_smul,vanish,mul_zero]

/-- The first two parameters consist of the chosen chart coordinate and a
row avoiding its boundary. One further row separates a specified point
from its finite fibre. -/
private theorem chartProjection_at_point {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n δ : ℕ}
    (I : Ideal (Poly k n)) (hi : IsProjectiveIdeal I) (degree : DimDegree I 1 δ) (pos : 0<δ)
    (h : Fin n) (x : Vec k n) (on : x∈zeroLocus k I) (aff : x h≠0) :
    ∃ A : Matrix (Fin 3) (Fin n) ℤ, (∀ i j,(A i j).natAbs≤δ) ∧ A 0=Pi.single h 1 ∧
      (∀ z∈zeroLocus k I,intMap A z=0 → z=0) ∧ ∀ z∈zeroLocus k I,intMap A z=intMap A x → z=x := by
  have proper : X h∉I := fun inside ↦ aff ((aeval_X x h).symm.trans (on _ inside))
  obtain ⟨r,sr,kernel⟩ := chartBoundary_avoidingRow I hi degree h proper
  let last : Fin n → ℤ := Pi.single h 1
  let value (a : Fin n → ℤ) (z : Vec k n) := eval z (linForm (fun j ↦ (a j:k)))
  have chart (z : Vec k n) : value last z=z h := by simp [value,last,linForm,Pi.single_apply,ite_mul]
  let M : Matrix (Fin 2) (Fin n) ℤ := ![last,r]
  have row {m : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) (z : Vec k n) (i : Fin m) :
      intMap D z i=value (D i) z := by simp [intMap,value,linForm]
  have centre (z) (hz : z∈zeroLocus k I) (zero : intMap M z=0) : z=0 :=
    kernel z hz ((chart z).symm.trans ((row M z 0).symm.trans (congrFun zero 0)))
      ((row M z 1).symm.trans (congrFun zero 1))
  let f := projectionForms (k:=k) M
  have finite := finite_of_projectionCentre (E:=k) I hi.1 f (projectionForms_hom M) (fun z hz zeros ↦
    centre z hz (funext fun i ↦ (aeval_projectionForms M z i (K:=k)).symm.trans (zeros i)))
  let y := intMap M x
  have ny : y≠0 := fun eq ↦ aff ((chart x).symm.trans ((row M x 0).symm.trans (congrFun eq 0)))
  let S := {z∈zeroLocus k I | ∀ i,eval z (f i)=y i}
  have finiteS : S.Finite := projectionAlgebra_finite_fibre I f finite y
  obtain ⟨s,ss,sep⟩ := separating_fibre_row S finiteS
    (finiteLinearFibre_card I hi degree pos f (projectionForms_hom M) y ny finiteS) x
  let A : Matrix (Fin 3) (Fin n) ℤ := ![last,r,s]
  have first (z : Vec k n) (i : Fin 2) : intMap A z i.castSucc=intMap M z i := by
    fin_cases i <;> rfl
  have small (i j) : (A i j).natAbs≤δ := by
    fin_cases i
    · change (last j).natAbs≤δ
      by_cases jh : j=h
      · simpa [last,jh] using (show 1≤δ by omega)
      · simp [last,jh]
    · exact sr j
    · exact ss j
  refine ⟨A,small,rfl,fun z hz eq ↦ centre z hz
    (funext fun i ↦ (first z i).symm.trans (congrFun eq i.castSucc)),fun z hz eq ↦ ?_⟩
  apply sep z
  · refine ⟨hz,fun i ↦ (aeval_projectionForms M z i (K:=k)).trans ?_⟩
    exact (first z i).symm.trans ((congrFun eq i.castSucc).trans (first x i))
  · exact (row A z 2).symm.trans ((congrFun eq 2).trans (row A x 2))

/-- The image ideal of a degree-δ geometrically integral curve under
two bounded affine coordinates, with the chosen homogeneous coordinate
as the first row, is generated by a geometrically integral degree-δ
plane equation. -/
theorem boundedAffineCurveProjection {K : Type} [Field K] [CharZero K] {n δ : ℕ}
    (I : Ideal (Poly K n)) (hi : IsProjectiveIdeal I) (geom : primeGeometric I)
    (degree : DimDegree I 1 δ) (pos : 0<δ) (h : Fin n) (proper : X h∉I) :
    ∃ (A : Matrix (Fin 3) (Fin n) ℤ) (G : Poly K 3), (∀ i j,(A i j).natAbs≤δ) ∧
      A 0=Pi.single h 1 ∧ RingHom.ker (projectionMap I A)=Ideal.span {G} ∧ geoForm δ G ∧
      Module.Finite (projectionAlgebra I (projectionForms A)) (Poly K n ⧸ I) ∧ projectionGeometry I A G := by
  let _ : I.IsPrime := hi.2.1
  let R := Poly K n ⧸ I
  let q := Ideal.Quotient.mkₐ K I
  let L := FractionRing R
  let E := Alg L
  let ι := (algebraMap L E).comp (algebraMap R L)
  let _ : Algebra K E := (ι.comp (algebraMap K R)).toAlgebra
  let _ : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let _ : CharZero R := charZero_of_injective_algebraMap (algebraMap K R).injective
  let base : R →ₐ[K] E := {ι with commutes' := fun _ ↦ rfl}
  have inj : Function.Injective base := (algebraMap L E).injective.comp (IsFractionRing.injective R L)
  let pt (g : R →ₐ[K] E) (i : Fin n) := g (q (X i))
  have ev (g : R →ₐ[K] E) : aeval (R:=K) (pt g)=g.comp q := by ext i; simp [pt]
  have lies (g : R →ₐ[K] E) : pt g∈zeroLocus E I := fun p hp ↦ by
    rw [ev,AlgHom.comp_apply,show q p=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]
  have aff : pt base h≠0 := fun z ↦ proper (Ideal.Quotient.eq_zero_iff_mem.mp (inj (z.trans base.map_zero.symm)))
  let J := I.map (MvPolynomial.map (algebraMap K E))
  have extended : zeroLocus E J=zeroLocus E I := zeroLocus_extend_coefficients I
  obtain ⟨A,small,last,centre,unique⟩ := chartProjection_at_point J (projectiveIdeal_geometric_extension I hi geom)
    ((dimDegree_map_coefficients _ I hi.1).mpr degree) pos h (pt base) (extended ▸ lies base) aff
  rw [extended] at centre unique
  let B := projectionAlgebra I (projectionForms A)
  let fin : Module.Finite B R := finite_of_projectionCentre (E:=E) I hi.1 _ (projectionForms_hom A)
    (fun z hz zeros ↦ centre z hz (funext fun i ↦ (aeval_projectionForms A z i (K:=K)).symm.trans (zeros i)))
  let _ : Module.Finite B R := fin
  have conductor := projection_conductor_of_unique_lift B base inj (by
    intro g agree
    have same := unique (pt g) (lies g) (funext fun i ↦ by
      rw [←aeval_projectionForms (K:=K),←aeval_projectionForms (K:=K),ev,ev]
      exact agree ⟨q (projectionForms A i),Algebra.subset_adjoin (Set.mem_range_self i)⟩)
    have coincide := (ev g).symm.trans ((congrArg (aeval (R:=K)) same).trans (ev base))
    ext r
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective r
    exact DFunLike.congr_fun coincide p)
  obtain ⟨G,kernel,hG⟩ := finiteProjection_equation I hi geom degree A fin conductor
  exact ⟨A,G,small,last,kernel,hG,fin,projectionGeometry_of_conductor I hi A G kernel fin conductor⟩

end DimensionGrowth
